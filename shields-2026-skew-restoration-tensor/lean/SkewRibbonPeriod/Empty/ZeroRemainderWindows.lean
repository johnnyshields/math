-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ZeroRemainderWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ZeroRemainderWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ZeroRemainderWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.ZeroRemainderExit
import SkewRibbonPeriod.Empty.FineWilf

/-!
# The windows of the zero-remainder geometry

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:zero-remainder`): "Put `m = N - q = (L - B) g`.  The original first and last
`m` windows are actual connected diagrams with identical cores … `thm:contact-rigidity` makes the
windows literally equal.  This supplies all private `q` comparisons.  The original period supplies
the `p` cycle relation, and `L ≥ 2 max(A, B) ≥ A + B` gives the complete finite range.  All
`g`-bodies agree literally.  Hence the same original parent is `Row_L ∘_∅ T`."

* `words_shift_of_clock`: on a connected diagram `S` of span `N`, the clock identity
  `𝓛_s (N - s) s_S = 0`, windows with one core (equal height steps on `[1, m)` and `[s + 1, N)`,
  every window height at least its value at the right end), and no selected unit at the two cuts
  give `S`'s words `s`-periodic on `[1, N)`.
* `lineFactor_of_clocks`: a connected diagram with `𝒫(g, 0)`, span `L g`, no grid bits, and the
  clock identities at `p = A g` and `q = B g`, `gcd (A, B) = 1`, `A + B ≤ L`, is `T ∘_∅ Row_L`.
* `ZeroRemainderFrame`, `zeroRemainderBodies_of_frame`: the state of the proof before
  `m = N - q` is chosen, and the body equality from it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset Contacts Response

/-- **Shifted windows through the contact theorem.** -/
theorem words_shift_of_clock {S : Diagram} (hS : IsConnectedSkew S) {s M : ℕ} (hs : 1 ≤ s)
    (hM : 1 ≤ M) (hN : s + M = span S)
    (hclock : clockDer s (((span S : ℤ) - s : ℤ) : ℚ) (cellSchur S) = 0)
    (hd : ∀ k : ℕ, 1 ≤ k → k < M →
      wordA S k - wordB S k = wordA S ((k + s : ℕ) : ℤ) - wordB S ((k + s : ℕ) : ℤ))
    (hpos : ∀ x : ℤ, 1 ≤ x → x ≤ M → ∑ k ∈ Ico x (M : ℤ), (wordA S k - wordB S k) ≤ 0)
    (htot : ∑ k ∈ Ico 1 (M : ℤ), (wordA S k - wordB S k) = 0)
    (hm0 : wordA S M = 0) (hs0 : wordB S s = 0) :
    ∀ k : ℕ, 1 ≤ k → k < M →
      wordA S k = wordA S ((k + s : ℕ) : ℤ) ∧ wordB S k = wordB S ((k + s : ℕ) : ℤ) := by
  obtain ⟨n, P, hPS⟩ : ∃ (n : ℕ) (P : Profile n), cellProfile S = ⟨n, P⟩ := ⟨_, _, rfl⟩
  have hPs : cellSchur S = P.schur := by rw [cellSchur_of_isConnectedSkew hS, hPS]
  have hxi : (span S : ℤ) = P.xi 0 := by have := span_eq_xi_zero hS; rw [hPS] at this; exact this
  have rowsH : ∀ z : ℤ, z ∈ univ.image P.xi ↔
      z = span S ∨ (1 ≤ z ∧ z < span S ∧ wordB S z = 1) := by
    intro z; have := mem_xi_iff_word hS z; rw [hPS] at this; exact this
  have colsH : ∀ z : ℤ, z ∈ univ.image P.zeta ↔
      z = 0 ∨ (1 ≤ z ∧ z < span S ∧ wordA S z = 1) := by
    intro z; have := mem_zeta_iff_word hS z; rw [hPS] at this; exact this
  -- the window words
  let aE : ℤ → ℤ := fun k => wordA S k
  let bE : ℤ → ℤ := fun k => wordB S k
  let aF : ℤ → ℤ := fun k => wordA S (k + s)
  let bF : ℤ → ℤ := fun k => wordB S (k + s)
  have toNat_of : ∀ k ∈ Ico (1 : ℤ) M, ∃ k' : ℕ, (k' : ℤ) = k ∧ 1 ≤ k' ∧ k' < M := by
    intro k hk; rw [mem_Ico] at hk
    exact ⟨k.toNat, by omega, by omega, by omega⟩
  have hbE : Bits01 aE bE M := by
    intro k hk
    obtain ⟨k', rfl, h1, h2⟩ := toNat_of k hk
    exact words_bits hS (by exact_mod_cast h1) (by omega)
  have hbF : Bits01 aF bF M := by
    intro k hk
    obtain ⟨k', rfl, h1, h2⟩ := toNat_of k hk
    exact words_bits hS (by omega) (by omega)
  have hd' : ∀ k ∈ Ico (1 : ℤ) M, aE k - bE k = aF k - bF k := by
    intro k hk
    obtain ⟨k', rfl, h1, h2⟩ := toNat_of k hk
    have := hd k' h1 h2
    push_cast at this
    exact this
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  obtain ⟨Sd, hint, u1, u2, u3, u4⟩ := window_standing hM1 hbE hbF hd' hpos htot
  -- the label sets of the two windows
  have hEr : winRows bE M = rowsE (univ.image P.xi) M := by
    ext z; rw [mem_winRows]; unfold rowsE; rw [mem_insert, mem_filter, rowsH]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr ⟨h1, by omega, h3⟩, h2⟩
    · rintro (h | ⟨h1 | ⟨h1, -, h3⟩, h2⟩)
      · exact Or.inl h
      · omega
      · exact Or.inr ⟨h1, h2, h3⟩
  have hEc : winCols aE M = colsE (univ.image P.zeta) M := by
    ext z; rw [mem_winCols]; unfold colsE; rw [mem_filter, colsH]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact ⟨Or.inl h, by omega⟩
      · exact ⟨Or.inr ⟨h1, by omega, h3⟩, h2.le⟩
    · rintro ⟨h | ⟨h1, -, h3⟩, h2⟩
      · exact Or.inl h
      · rcases h2.lt_or_eq with h2 | h2
        · exact Or.inr ⟨h1, h2, h3⟩
        · rw [h2] at h3; change wordA S M = 1 at h3; omega
  have hFr : winRows bF M = rowsF (univ.image P.xi) s := by
    ext z; rw [mem_winRows]; unfold rowsF; rw [mem_image_sub, mem_filter, rowsH]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact ⟨Or.inl (by rw [h]; omega), by omega⟩
      · exact ⟨Or.inr ⟨by omega, by omega, h3⟩, by omega⟩
    · rintro ⟨h | ⟨h1, h2, h3⟩, h4⟩
      · exact Or.inl (by omega)
      · rcases (show z = 0 ∨ 1 ≤ z by omega) with hz | hz
        · subst hz; simp only [zero_add] at h3; rw [hs0] at h3; omega
        · exact Or.inr ⟨hz, by omega, h3⟩
  have hFc : winCols aF M = colsF (univ.image P.zeta) s := by
    ext z; rw [mem_winCols]; unfold colsF; rw [mem_insert, mem_image_sub, mem_filter, colsH]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr ⟨by omega, by omega, h3⟩, by omega⟩
    · rintro (h | ⟨h | ⟨h1, h2, h3⟩, h4⟩)
      · exact Or.inl h
      · omega
      · exact Or.inr ⟨by omega, by omega, h3⟩
  -- the contact theorem
  have hNmem : P.xi 0 ∈ univ.image P.xi := mem_image_of_mem _ (mem_univ _)
  have h0 : (0 : ℤ) ∈ univ.image P.zeta := by
    rw [← P.zeta_last]; exact mem_image_of_mem _ (mem_univ _)
  have hc : ((univ.image P.zeta).erase 0).card = ((univ.image P.xi).erase (P.xi 0)).card := by
    rw [card_erase_of_mem h0, card_erase_of_mem hNmem, card_image_of_injective _
      P.zeta_strictAnti.injective, card_image_of_injective _ P.xi_strictAnti.injective]
  have hclock' : clockDer s ((P.xi 0 - s : ℤ) : ℚ) P.schur = 0 := by rw [← hxi, ← hPs]; exact hclock
  have hW := wittK_srcF_eq_zero P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti P.zeta_last
    (fun k => by have := P.xi_sub_zeta k; have := P.r_pos k; omega) hs (P.xi_pos 0) hclock'
    (kappa_ne_zero_profile P)
  rw [← srcF_desc_eq P hc] at hW
  have em : P.xi 0 - (s : ℤ) = (M : ℤ) := by rw [← hxi]; omega
  have hsN : (s : ℤ) < P.xi 0 := by rw [← hxi]; omega
  have hZ := window_match (heights_profile P) hNmem h0 hs hsN hc (em ▸ Sd) (em ▸ hint)
    (by rw [em, u1, hEr]) (by rw [em, u2, hEc]) (by rw [em, u3, hFr]) (by rw [em, u4, hFc]) hW
  rw [em] at hZ
  have hw := words_eq_of_restored_eq hbE hbF hd' hZ
  intro k h1 h2
  obtain ⟨a, b⟩ := hw k (by rw [mem_Ico]; constructor <;> omega)
  have e : ((k + s : ℕ) : ℤ) = (k : ℤ) + s := by push_cast; ring
  rw [e]
  exact ⟨a, b⟩

/-- **Two clocks force a row factor.**  A connected diagram `S` with `𝒫(g, 0)`, span `L g`, no
grid bits, and the clock identities at `p = A g` and `q = B g`, `gcd (A, B) = 1`, `A + B ≤ L`, is
a translate of `Row_L ∘_∅ T` with `span T = g`. -/
theorem rowFactor_of_clocks {S : Diagram} (hS : IsConnectedSkew S) {A B g L : ℕ} (hg : 1 ≤ g)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : Nat.Coprime A B) (hL : A + B ≤ L)
    (hspan : span S = L * g) (hP : HasPHeights S g 0)
    (hgrid : ∀ j : ℕ, 1 ≤ j → j < L →
      wordA S ((j * g : ℕ) : ℤ) = 0 ∧ wordB S ((j * g : ℕ) : ℤ) = 0)
    (hcA : clockDer (A * g) (((span S : ℤ) - (A * g : ℕ) : ℤ) : ℚ) (cellSchur S) = 0)
    (hcB : clockDer (B * g) (((span S : ℤ) - (B * g : ℕ) : ℤ) : ℚ) (cellSchur S) = 0) :
    ∃ (T : Diagram) (v : ℤ × ℤ), IsConnectedSkew T ∧ span T = g ∧
      S = SkewGluing.translate v ((emptyMarkH T).compose (rowCells 0 (L : ℤ))) := by
  -- the heights
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℤ, ∀ j, f j = SkewGluing.height S (minContent S + j) :=
    ⟨_, fun _ => rfl⟩
  have hstep : ∀ j : ℤ, f j - f (j - 1) = wordA S j - wordB S j := fun j => by
    rw [hf, hf]; exact height_step_words S j
  have hsplit : span S / g = L := by rw [hspan, Nat.mul_div_cancel _ (by omega)]
  have hper1 : ∀ k : ℕ, 1 ≤ k → k + g < L * g → f ((k + g : ℕ) : ℤ) = f k := by
    intro k h1 h2
    have := hP.2.2.2.1 k (by omega) (by rw [hsplit]; exact h2)
    rw [hf, hf]; exact this
  have hper : ∀ j k : ℕ, 1 ≤ k → k + j * g < L * g → f ((k + j * g : ℕ) : ℤ) = f k := by
    intro j
    induction j with
    | zero => intro k _ _; simp
    | succ j ih =>
      intro k h1 h2
      have e : k + (j + 1) * g = (k + j * g) + g := by ring
      rw [e, hper1 _ (by omega) (by rw [← e]; exact h2)]
      exact ih k h1 (by nlinarith)
  have hsing : ∀ j : ℕ, j < L → f ((j * g : ℕ) : ℤ) = 1 ∧ f (((j + 1) * g - 1 : ℕ) : ℤ) = 1 := by
    intro j hj
    obtain ⟨s1, s2⟩ := hP.2.2.2.2 j (by rw [hsplit]; exact hj)
    simp only [zero_add] at s1
    rw [hf, hf]; exact ⟨s1.height_eq, s2.height_eq⟩
  have hfpos : ∀ j : ℤ, 0 ≤ j → j < span S → 1 ≤ f j := fun j h1 h2 => by
    rw [hf]; exact Response.height_pos_of_mem hS h1 h2
  -- the shifted windows at `c g`, for `c = A` and `c = B`
  have shift : ∀ c : ℕ, 1 ≤ c → c < L →
      clockDer (c * g) (((span S : ℤ) - (c * g : ℕ) : ℤ) : ℚ) (cellSchur S) = 0 →
      ∀ k : ℕ, 1 ≤ k → k < (L - c) * g →
        wordA S k = wordA S ((k + c * g : ℕ) : ℤ) ∧ wordB S k = wordB S ((k + c * g : ℕ) : ℤ) := by
    intro c hc1 hcL hclock
    set M := (L - c) * g with hM
    have hMc : c * g + M = L * g := by
      rw [hM, ← Nat.add_mul, Nat.add_sub_cancel' hcL.le]
    have hM1 : 1 ≤ M := by rw [hM]; exact Nat.mul_pos (by omega) (by omega)
    refine words_shift_of_clock hS (Nat.mul_pos (by omega) (by omega)) hM1
      (by rw [hspan, hMc]) hclock (fun k h1 h2 => ?_) (fun x h1 h2 => ?_) ?_ ?_ ?_
    · rw [← hstep, ← hstep]
      have e1 : f ((k + c * g : ℕ) : ℤ) = f k := hper c k h1 (by omega)
      have e2 : f (((k + c * g : ℕ) : ℤ) - 1) = f ((k : ℤ) - 1) := by
        rcases Nat.lt_or_ge 1 k with hk | hk
        · have := hper c (k - 1) (by omega) (by omega)
          have c1 : ((k - 1 + c * g : ℕ) : ℤ) = ((k + c * g : ℕ) : ℤ) - 1 := by push_cast; omega
          have c2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [c1, c2] at this; exact this
        · have hk1 : k = 1 := by omega
          subst hk1
          have a1 := (hsing c hcL).1
          have a0 := (hsing 0 (by omega)).1
          simp only [zero_mul, Nat.cast_zero] at a0
          have c1 : ((1 + c * g : ℕ) : ℤ) - 1 = ((c * g : ℕ) : ℤ) := by push_cast; ring
          rw [c1, a1]; simp [a0]
      rw [e1, e2]
    · have hs := sum_Ico_sub_pred f h2
      rw [show ∑ k ∈ Ico x (M : ℤ), (wordA S k - wordB S k) =
          ∑ k ∈ Ico x (M : ℤ), (f k - f (k - 1)) from sum_congr rfl fun k _ => (hstep k).symm, hs]
      have hfm : f ((M : ℤ) - 1) = 1 := by
        have := (hsing (L - c - 1) (by omega)).2
        have e : (((L - c - 1 + 1) * g - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by
          rw [hM, show L - c - 1 + 1 = L - c by omega]
          push_cast [show 1 ≤ (L - c) * g from hM1]; ring
        rwa [e] at this
      have := hfpos (x - 1) (by omega) (by rw [hspan]; push_cast; omega)
      omega
    · rw [show ∑ k ∈ Ico (1 : ℤ) (M : ℤ), (wordA S k - wordB S k) =
          ∑ k ∈ Ico (1 : ℤ) (M : ℤ), (f k - f (k - 1)) from sum_congr rfl fun k _ =>
            (hstep k).symm, sum_Ico_sub_pred f (by omega)]
      have hfm : f ((M : ℤ) - 1) = 1 := by
        have := (hsing (L - c - 1) (by omega)).2
        have e : (((L - c - 1 + 1) * g - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by
          rw [hM, show L - c - 1 + 1 = L - c by omega]
          push_cast [show 1 ≤ (L - c) * g from hM1]; ring
        rwa [e] at this
      have := (hsing 0 (by omega)).1
      simp only [zero_mul, Nat.cast_zero] at this
      simp [hfm, this]
    · exact (hgrid (L - c) (by omega) (by omega)).1
    · exact (hgrid c hc1 hcL).2
  have hAL : A < L := by omega
  have hBL : B < L := by omega
  have shA := shift A hA hAL hcA
  have shB := shift B hB hBL hcB
  -- the bodies
  let body : ℕ → ℕ → ℤ × ℤ := fun i r =>
    if 1 ≤ r ∧ r < g then (wordA S ((i * g + r : ℕ) : ℤ), wordB S ((i * g + r : ℕ) : ℤ))
    else (0, 0)
  have hbody : ∀ c : ℕ, 1 ≤ c → c < L →
      (∀ k : ℕ, 1 ≤ k → k < (L - c) * g →
        wordA S k = wordA S ((k + c * g : ℕ) : ℤ) ∧ wordB S k = wordB S ((k + c * g : ℕ) : ℤ)) →
      ∀ i, i + c < L → body i = body (i + c) := by
    intro c hc1 hcL hsh i hi
    funext r
    simp only [body]
    split_ifs with hr
    · have hk : i * g + r < (L - c) * g := by
        have : (i + 1) * g ≤ (L - c) * g := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      obtain ⟨a, b⟩ := hsh (i * g + r) (by omega) hk
      have e : i * g + r + c * g = (i + c) * g + r := by ring
      rw [e] at a b
      rw [a, b]
    · rfl
  have hall : ∀ i, i < L → body i = body 0 := fun i hi =>
    fine_wilf body hA hB hAB hL (fun i h => hbody A hA hAL shA i h)
      (fun i h => hbody B hB hBL shB i h) hi
  -- the shift by `g`
  have hsh : ∀ k : ℕ, 1 ≤ k → g + k < L * g →
      wordA S ((g + k : ℕ) : ℤ) = wordA S k ∧ wordB S ((g + k : ℕ) : ℤ) = wordB S k := by
    intro k h1 h2
    have hkq : k / g * g + k % g = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k g
    have hle : k / g * g ≤ k := Nat.div_mul_le_self k g
    have hi : k / g + 1 < L := by
      by_contra hc
      have h3 : L * g ≤ (k / g + 1) * g := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h3
      omega
    by_cases hr : k % g = 0
    · have hdk : k / g * g = k := by omega
      have hj1 : 1 ≤ k / g := by
        rcases Nat.eq_zero_or_pos (k / g) with h | h
        · rw [h, zero_mul] at hdk; omega
        · exact h
      have e1 : g + k = (k / g + 1) * g := by rw [Nat.add_mul, one_mul, hdk]; ring
      have e2 : ((k : ℕ) : ℤ) = ((k / g * g : ℕ) : ℤ) := by rw [hdk]
      obtain ⟨a1, b1⟩ := hgrid (k / g + 1) (by omega) hi
      obtain ⟨a0, b0⟩ := hgrid (k / g) hj1 (by omega)
      refine ⟨?_, ?_⟩
      · rw [e1, a1, e2, a0]
      · rw [e1, b1, e2, b0]
    · have hb := congrFun ((hall (k / g + 1) hi).trans (hall (k / g) (by omega)).symm) (k % g)
      have hrr : 1 ≤ k % g ∧ k % g < g := ⟨Nat.pos_of_ne_zero hr, Nat.mod_lt _ (by omega)⟩
      simp only [body, hrr, and_self, ↓reduceIte] at hb
      have e1 : (k / g + 1) * g + k % g = g + k := by rw [Nat.add_mul, one_mul]; omega
      rw [e1, hkq] at hb
      exact ⟨congrArg Prod.fst hb, congrArg Prod.snd hb⟩
  have hg1 : f ((g - 1 : ℕ) : ℤ) = 1 := by
    have := (hsing 0 (by omega)).2
    simpa using this
  rw [hf] at hg1
  exact eq_rowFactor_of_shift hS (by omega) hg hspan hg1 hgrid hsh

/-! ### The frame of the zero-remainder geometry -/

/-- The span of a parent is at least twice its period. -/
theorem two_period_le_span {χ : Chart} {F : Diagram} (hχ : χ.IsProperLegal)
    (hF : χ.IsChartOf F) : 2 * χ.period ≤ span F := by
  obtain ⟨t, rfl⟩ := hF
  rw [span_translate]
  have h := span_compose hχ.1 hχ.2.2.2
  have hs := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hp : 0 < χ.ω.period := hχ.2.2.2.period_pos
  have hw : (0 : ℤ) ≤ χ.ω.width := by positivity
  change 2 * χ.ω.period ≤ (span (χ.ω.compose χ.D) : ℤ)
  rw [h]
  have : (2 : ℤ) ≤ span χ.D := by exact_mod_cast hs
  nlinarith

/-- The frame of `prop:zero-remainder` at one parent `S` (an original parent or its
antitranspose): `𝒫(g, 0)` heights, span `L g`, no grid bits, and the two ordinary clocks
`N - p`, `N - q`. -/
structure ZeroRemainderFrameAt (S : Diagram) (A B g L : ℕ) : Prop where
  heights : HasPHeights S g 0
  span_eq : span S = L * g
  grid : ∀ j : ℕ, 1 ≤ j → j < L →
    wordA S ((j * g : ℕ) : ℤ) = 0 ∧ wordB S ((j * g : ℕ) : ℤ) = 0
  clockA : clockDer (A * g) (((span S : ℤ) - (A * g : ℕ) : ℤ) : ℚ) (cellSchur S) = 0
  clockB : clockDer (B * g) (((span S : ℤ) - (B * g : ℕ) : ℤ) : ℚ) (cellSchur S) = 0

/-- **The frame of `prop:zero-remainder`** (statement): in either case of the proposition, with
`p = A g`, `q = B g`, `gcd (A, B) = 1`, one original parent, in its own frame or antitransposed,
carries `ZeroRemainderFrameAt`.  This is the paper's proof up to "Put `m = N - q`": the descent to
`𝒫(g, 0)`, the line orientation of the selected-grid ribbons (no grid bits), and the two ordinary
clocks of the absent-grid frame. -/
def ZeroRemainderFrame : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    ((markKind χ.ω = .empty ∧ markKind χ'.ω ≠ .empty ∨
        markKind χ.ω ≠ .empty ∧ markKind χ'.ω = .empty) ∨
      (IsLine χ.D ∧ IsLine χ'.D ∧ Nat.gcd c.p c.q ∣ span F ∧
        (markKind χ.ω ≠ .empty ∨ markKind χ'.ω ≠ .empty))) →
    ∀ A B g : ℕ, c.p = A * g → c.q = B * g → Nat.Coprime A B → 0 < g →
      ∃ (S : Diagram) (L : ℕ), S ∈ ({F, H, antitranspose F, antitranspose H} : Set Diagram) ∧
        ZeroRemainderFrameAt S A B g L

/-- **The body equality from the frame**: the windows at `N - q` and `N - p` through the contact
theorem, Fine--Wilf, and the row factor. -/
theorem zeroRemainderBodies_of_frame (hZ : ZeroRemainderFrame) : ZeroRemainderBodies := by
  intro n F H χ χ' c hnd hcase
  obtain ⟨A, B, g, hpA, hqB, hAB, hB, hBA, hg⟩ := gcd_data c.q_pos c.q_lt_p hnd
  obtain ⟨S, L, hS, fr⟩ := hZ c hnd hcase A B g hpA hqB hAB hg
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hspF : span H = span F := (span_eq_of_cellSchur_eq hFc hHc c.schur).symm
  have hSc : IsConnectedSkew S ∧ span S = span F := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact ⟨hFc, rfl⟩
    · exact ⟨hHc, hspF⟩
    · exact ⟨isConnectedSkew_antitranspose hFc, span_antitranspose⟩
    · exact ⟨isConnectedSkew_antitranspose hHc, by rw [span_antitranspose, hspF]⟩
  -- `L ≥ A + B`
  have ep : (c.p : ℤ) = χ.period := Int.toNat_of_nonneg (by
    have h1 := c.minH.1.2.2.2.period_pos
    have h2 := c.larger
    change 0 ≤ χ.ω.period
    change 0 < χ'.ω.period at h1
    change χ'.ω.period < χ.ω.period at h2
    omega)
  have eq : (c.q : ℤ) = χ'.period := Int.toNat_of_nonneg c.minH.1.2.2.2.period_pos.le
  have h2p := two_period_le_span c.minF.1 c.minF.2.1
  have h2q := two_period_le_span c.minH.1 c.minH.2.1
  rw [← ep, hpA] at h2p
  rw [← eq, hqB, hspF] at h2q
  have hsL : (span F : ℤ) = ((L * g : ℕ) : ℤ) := by rw [← hSc.2, fr.span_eq]
  rw [hsL] at h2p h2q
  have hLA : 2 * A ≤ L := by
    have : 2 * (A * g) ≤ L * g := by exact_mod_cast h2p
    exact Nat.le_of_mul_le_mul_right (by nlinarith) hg
  have hLB : 2 * B ≤ L := by
    have : 2 * (B * g) ≤ L * g := by exact_mod_cast h2q
    exact Nat.le_of_mul_le_mul_right (by nlinarith) hg
  obtain ⟨T, v, hT, hTs, hTe⟩ := rowFactor_of_clocks hSc.1 hg (by omega) (by omega) hAB
    (by omega) fr.span_eq fr.heights fr.grid fr.clockA fr.clockB
  have hgcd : Nat.gcd c.p c.q = g := by
    rw [hpA, hqB, Nat.gcd_mul_right, hAB, one_mul]
  exact ⟨T, L, hT, by rw [hTs, hgcd], by omega, v, S, hS, hTe⟩

/-- **`prop:zero-remainder` (ii)**, from the frame. -/
theorem zeroRemainderOneEmpty_of_frame (hZ : ZeroRemainderFrame) : ZeroRemainderOneEmpty :=
  zeroRemainderOneEmpty_of_bodies (zeroRemainderBodies_of_frame hZ)

/-- **`prop:zero-remainder` (i)**, from the frame. -/
theorem zeroRemainderLines_of_frame (hZ : ZeroRemainderFrame) : ZeroRemainderLines :=
  zeroRemainderLines_of_bodies (zeroRemainderBodies_of_frame hZ)

end SkewRibbonPeriod
