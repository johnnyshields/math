-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamExit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamExit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamExit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamWindows

/-!
# `lem:empty-seams` and `prop:empty-exit`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `lem:empty-seams`, `prop:empty-exit`).

* `window_data_of_rows`: for row presentations `Row_B ∘_∅ E` and `Row_A ∘_∅ U` of one function,
  where `U` has `𝒫(g, 0)` and near joins at every `j g`, the window data of the case `μ = 1`, with
  the reconstruction "equal windows give `U = B_0 ∘_∅ Row_B`".  The first window reads the words of
  `U` on `[1, (B - 1) g)` and the last window the words of `U` on `[g + 1, B g)`; they have one core
  because the heights of `U` are `g`-periodic, and the restored sets satisfy the standing data of
  the contact theorem because every window height is at least its value `1` at the right end.
* `emptySeamsFactors`: `EmptySeamsFactors`, from the cited ribbon classification.
* `emptyExit`: **`prop:empty-exit`**.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset Contacts

/-- Telescoping over an integer interval. -/
theorem sum_Ico_sub_pred (f : ℤ → ℤ) {x m : ℤ} (h : x ≤ m) :
    ∑ k ∈ Ico x m, (f k - f (k - 1)) = f (m - 1) - f (x - 1) := by
  induction m, h using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    have e : Ico x (n + 1) = insert n (Ico x n) := by ext y; simp [mem_Ico]; omega
    rw [e, sum_insert (by simp), ih]
    ring_nf

/-- The words of `Row_A ∘_∅ U` off the multiples of `span U`. -/
theorem words_rowParent {U : Diagram} (hU : IsConnectedSkew U) {A : ℕ} (hA : 1 ≤ A) {x : ℕ}
    (h1 : 1 ≤ x) (h2 : x < A * span U) (h0 : x % span U ≠ 0) :
    wordA ((emptyMarkH U).compose (rowCells 0 (A : ℤ))) x = wordA U (x % span U : ℕ) ∧
      wordB ((emptyMarkH U).compose (rowCells 0 (A : ℤ))) x = wordB U (x % span U : ℕ) := by
  have hle := isLegalEmpty_emptyMarkH hU
  have hR : IsConnectedSkew (rowCells 0 (A : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hsR : span (rowCells 0 (A : ℤ)) = A := by
    have := card_rowCells A
    rw [← (card_eq_span_of_line (Or.inl ⟨0, fun x hx =>
      (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (A : ℤ) from hx)).1⟩))]
    simpa using this
  have hper := period_toNat_emptyMarkH hU
  have hsp : span ((emptyMarkH U).compose (rowCells 0 (A : ℤ))) = A * span U := by
    rw [span_compose_empty hle hR, hper, hsR]
  have h0' : x % (emptyMarkH U).period.toNat ≠ 0 := by rw [hper]; exact h0
  have h2' : x < span ((emptyMarkH U).compose (rowCells 0 (A : ℤ))) := by rw [hsp]; exact h2
  have a := wordA_compose_empty_off hle hR h1 h2' h0'
  have b := wordB_compose_empty_off hle hR h1 h2' h0'
  rw [hper] at a b
  exact ⟨a, b⟩

theorem mem_image_sub {S : Finset ℤ} {s z : ℤ} : z ∈ S.image (· - s) ↔ z + s ∈ S := by
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨z + s, h, by ring⟩

set_option maxHeartbeats 400000 in
-- The proof carries both windows' label sets and their standing data in one context.
/-- **The window data of the case `μ = 1`.** -/
theorem window_data_of_rows {E U : Diagram} (hE : IsConnectedSkew E) (hU : IsConnectedSkew U)
    {A B g : ℕ} (hAB : Nat.Coprime A B) (hBA : B < A) (hB : 2 ≤ B) (hg : 1 ≤ g)
    (hpE : span E = A * g) (hqU : span U = B * g) (hP : HasPHeights U g 0)
    (hnear : ∀ j : ℕ, 1 ≤ j → j < B →
      wordA U ((j * g : ℕ) : ℤ) = 0 ∧ wordB U ((j * g : ℕ) : ℤ) = 0)
    (hs : cellSchur ((emptyMarkH E).compose (rowCells 0 (B : ℤ))) =
      cellSchur ((emptyMarkH U).compose (rowCells 0 (A : ℤ)))) :
    ∃ d : EmptyWindowData, d.E = E ∧ d.U = U ∧
      d.P.schur = cellSchur ((emptyMarkH U).compose (rowCells 0 (A : ℤ))) ∧
      (d.ZE = d.ZF → NativeLineFactor U) := by
  have hle := isLegalEmpty_emptyMarkH hU
  have hR : IsConnectedSkew (rowCells 0 (A : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hspan0 : span ((emptyMarkH U).compose (rowCells 0 (A : ℤ))) = A * span U := by
    have hsR : span (rowCells 0 (A : ℤ)) = A := by
      have := card_rowCells A
      rw [← (card_eq_span_of_line (Or.inl ⟨0, fun x hx =>
        (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (A : ℤ) from hx)).1⟩))]
      simpa using this
    rw [span_compose_empty hle hR, period_toNat_emptyMarkH hU, hsR]
  have wPar := fun (x : ℕ) (h1 : 1 ≤ x) (h2 : x < A * span U) (h0 : x % span U ≠ 0) =>
    words_rowParent hU (A := A) (by omega) h1 h2 h0
  have hH'0 : IsConnectedSkew ((emptyMarkH U).compose (rowCells 0 (A : ℤ))) :=
    hle.1.isConnectedSkew_compose hR
  generalize hH'eq : (emptyMarkH U).compose (rowCells 0 (A : ℤ)) = H' at hs hspan0 wPar hH'0 ⊢
  have hH' := hH'0
  obtain ⟨n, P, hPH⟩ : ∃ (n : ℕ) (P : Profile n), cellProfile H' = ⟨n, P⟩ := ⟨_, _, rfl⟩
  have hPs : cellSchur H' = P.schur := by rw [cellSchur_of_isConnectedSkew hH', hPH]
  have hspH : span H' = A * (B * g) := by rw [hspan0, hqU]
  have hN : P.xi 0 = ((A * B * g : ℕ) : ℤ) := by
    have := span_eq_xi_zero hH'
    rw [hPH] at this
    rw [← this, hspH]; push_cast; ring
  -- the two window positions
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (B - 1) * g := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (M : ℤ) := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℤ, s = ((A * B * g - (B - 1) * g : ℕ) : ℤ) := ⟨_, rfl⟩
  have hMg : M + g = B * g := by
    rw [hM]
    have h1 : (B - 1) * g + g = (B - 1 + 1) * g := by ring
    rw [h1, Nat.sub_add_cancel (by omega)]
  have hMN : M < A * (B * g) := by
    have : B * g ≤ A * (B * g) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hA1 : (A - 1) * (B * g) + B * g = A * (B * g) := by
    have h1 : (A - 1) * (B * g) + B * g = (A - 1 + 1) * (B * g) := by ring
    rw [h1, Nat.sub_add_cancel (by omega)]
  have eAB : A * B * g = A * (B * g) := by ring
  have hsN' : A * B * g - (B - 1) * g = (A - 1) * (B * g) + g := by rw [eAB]; omega
  have hsN : s + m = ((A * (B * g) : ℕ) : ℤ) := by
    rw [hsdef, hsN', hm, ← hA1, ← hMg]; push_cast; ring
  have hs_eq : ∀ k : ℕ, ((k : ℤ) + s) = (((A - 1) * (B * g) + (g + k) : ℕ) : ℤ) := by
    intro k
    rw [hsdef, hsN']; push_cast; ring
  have hmodgen : ∀ r, r < B * g → ((A - 1) * (B * g) + r) % (B * g) = r := by
    intro r hr; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  -- words of `H'`
  have wLow : ∀ k : ℕ, 1 ≤ k → k < B * g →
      wordA H' k = wordA U k ∧ wordB H' k = wordB U k := by
    intro k h1 h2
    have hk0 : k % span U ≠ 0 := by rw [hqU, Nat.mod_eq_of_lt h2]; omega
    obtain ⟨a, b⟩ := wPar k h1 (by rw [hqU]; nlinarith) hk0
    rw [hqU, Nat.mod_eq_of_lt h2] at a b
    exact ⟨a, b⟩
  have wHigh : ∀ k : ℕ, 1 ≤ k → k < M →
      wordA H' ((k : ℤ) + s) = wordA U ((g + k : ℕ) : ℤ) ∧
        wordB H' ((k : ℤ) + s) = wordB U ((g + k : ℕ) : ℤ) := by
    intro k h1 h2
    rw [hs_eq k]
    have hmod : ((A - 1) * (B * g) + (g + k)) % span U = g + k := by
      rw [hqU]; exact hmodgen _ (by omega)
    obtain ⟨a, b⟩ := wPar ((A - 1) * (B * g) + (g + k)) (by omega) (by rw [hqU]; omega)
      (by rw [hmod]; omega)
    rw [hmod] at a b
    exact ⟨a, b⟩
  -- heights of `U`
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℤ, ∀ j, f j = SkewGluing.height U (minContent U + j) :=
    ⟨_, fun _ => rfl⟩
  have hstep : ∀ j : ℤ, f j - f (j - 1) = wordA U j - wordB U j := fun j => by
    rw [hf, hf]; exact height_step_words U j
  have hsplit : span U / g = B := by rw [hqU, Nat.mul_div_cancel _ (by omega)]
  have hper : ∀ k : ℕ, 1 ≤ k → k + g < B * g → f ((k + g : ℕ) : ℤ) = f k := by
    intro k h1 h2
    have := hP.2.2.2.1 k (by omega) (by rw [hsplit]; exact h2)
    rw [hf, hf]; exact this
  have hsing : ∀ j : ℕ, j < B → f ((j * g : ℕ) : ℤ) = 1 ∧ f (((j + 1) * g - 1 : ℕ) : ℤ) = 1 := by
    intro j hj
    obtain ⟨s1, s2⟩ := hP.2.2.2.2 j (by rw [hsplit]; exact hj)
    simp only [zero_add] at s1
    rw [hf, hf]; exact ⟨s1.height_eq, s2.height_eq⟩
  have hfpos : ∀ j : ℤ, 0 ≤ j → j < span U → 1 ≤ f j := fun j h1 h2 => by
    rw [hf]; exact Response.height_pos_of_mem hU h1 h2
  -- the window words
  let aE : ℤ → ℤ := fun k => wordA H' k
  let bE : ℤ → ℤ := fun k => wordB H' k
  let aF : ℤ → ℤ := fun k => wordA H' (k + s)
  let bF : ℤ → ℤ := fun k => wordB H' (k + s)
  have toNat_of : ∀ k ∈ Ico 1 m, ∃ k' : ℕ, (k' : ℤ) = k ∧ 1 ≤ k' ∧ k' < M := by
    intro k hk; rw [mem_Ico] at hk
    exact ⟨k.toNat, by omega, by omega, by omega⟩
  have hbE : Bits01 aE bE m := by
    intro k hk
    obtain ⟨k', rfl, h1, h2⟩ := toNat_of k hk
    exact words_bits hH' (by exact_mod_cast h1) (by rw [hspH]; exact_mod_cast hMN.trans' h2)
  have hbF : Bits01 aF bF m := by
    intro k hk
    obtain ⟨k', rfl, h1, h2⟩ := toNat_of k hk
    have := hs_eq k'
    refine words_bits hH'
      (by rw [this]; exact_mod_cast (by omega : 1 ≤ (A - 1) * (B * g) + (g + k'))) ?_
    rw [this, hspH]
    exact_mod_cast (by omega : (A - 1) * (B * g) + (g + k') < A * (B * g))
  have hdE : ∀ k : ℕ, 1 ≤ k → k < M → aE k - bE k = f k - f (k - 1) := by
    intro k h1 h2
    obtain ⟨a, b⟩ := wLow k h1 (by omega)
    change wordA H' k - wordB H' k = _
    rw [a, b, hstep]
  have hdF : ∀ k : ℕ, 1 ≤ k → k < M → aF k - bF k = f k - f (k - 1) := by
    intro k h1 h2
    obtain ⟨a, b⟩ := wHigh k h1 h2
    change wordA H' ((k : ℤ) + s) - wordB H' ((k : ℤ) + s) = _
    rw [a, b, ← hstep]
    have e1 : f ((g + k : ℕ) : ℤ) = f k := by
      rw [show g + k = k + g by ring]; exact hper k h1 (by omega)
    have e2 : f (((g + k : ℕ) : ℤ) - 1) = f ((k : ℤ) - 1) := by
      rcases Nat.lt_or_ge 1 k with hk | hk
      · have := hper (k - 1) (by omega) (by omega)
        have c1 : (((k - 1 + g : ℕ)) : ℤ) = ((g + k : ℕ) : ℤ) - 1 := by push_cast; omega
        have c2 : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by omega
        rw [c1, c2] at this; exact this
      · have hk1 : k = 1 := by omega
        subst hk1
        have a1 := (hsing 1 (by omega)).1
        have a0 := (hsing 0 (by omega)).1
        simp only [one_mul, zero_mul] at a1 a0
        have c1 : ((g + 1 : ℕ) : ℤ) - 1 = ((g : ℕ) : ℤ) := by push_cast; ring
        rw [c1, a1]; simp only [Nat.cast_one, sub_self]; rw [← a0]; simp
    rw [e1, e2]
  have hd : ∀ k ∈ Ico 1 m, aE k - bE k = aF k - bF k := by
    intro k hk
    obtain ⟨k', rfl, h1, h2⟩ := toNat_of k hk
    rw [hdE k' h1 h2, hdF k' h1 h2]
  have hM1 : 1 ≤ M := by rw [hM]; have : 1 ≤ B - 1 := by omega
                         nlinarith
  have hfm : f (m - 1) = 1 := by
    have := (hsing (B - 2) (by omega)).2
    have e : (((B - 2 + 1) * g - 1 : ℕ) : ℤ) = m - 1 := by
      rw [hm, hM, show B - 2 + 1 = B - 1 by omega]
      push_cast [show 1 ≤ (B - 1) * g by nlinarith]; ring
    rwa [e] at this
  have hsum : ∀ x : ℤ, 1 ≤ x → x ≤ m → ∑ k ∈ Ico x m, (aE k - bE k) = f (m - 1) - f (x - 1) := by
    intro x h1 h2
    rw [← sum_Ico_sub_pred f h2]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have := hdE k.toNat (by omega) (by omega)
    rwa [show ((k.toNat : ℕ) : ℤ) = k by omega] at this
  have hpos : ∀ x, 1 ≤ x → x ≤ m → ∑ k ∈ Ico x m, (aE k - bE k) ≤ 0 := by
    intro x h1 h2
    rw [hsum x h1 h2, hfm]
    have := hfpos (x - 1) (by omega) (by rw [hqU]; push_cast; omega)
    omega
  have htot : ∑ k ∈ Ico 1 m, (aE k - bE k) = 0 := by
    rw [hsum 1 le_rfl (by omega), hfm]
    have := (hsing 0 (by omega)).1
    simp only [zero_mul, Nat.cast_zero] at this
    simp [this]
  have hm1 : (1 : ℤ) ≤ m := by rw [hm]; exact_mod_cast hM1
  obtain ⟨S, hint, u1, u2, u3, u4⟩ := window_standing hm1 hbE hbF hd hpos htot
  -- the window label sets
  have rowsH : ∀ z : ℤ, z ∈ univ.image P.xi ↔
      z = ((A * (B * g) : ℕ) : ℤ) ∨ (1 ≤ z ∧ z < ((A * (B * g) : ℕ) : ℤ) ∧ wordB H' z = 1) := by
    intro z; have := mem_xi_iff_word hH' z; rw [hPH] at this; rw [this, hspH]
  have colsH : ∀ z : ℤ, z ∈ univ.image P.zeta ↔
      z = 0 ∨ (1 ≤ z ∧ z < ((A * (B * g) : ℕ) : ℤ) ∧ wordA H' z = 1) := by
    intro z; have := mem_zeta_iff_word hH' z; rw [hPH] at this; rw [this, hspH]
  have hmN : m < ((A * (B * g) : ℕ) : ℤ) := by rw [hm]; exact_mod_cast hMN
  have hm0 : wordA H' m = 0 := by
    have := (wLow M hM1 (by omega)).1
    rw [hm, this, hM]
    exact (hnear (B - 1) (by omega) (by omega)).1
  have hs0 : wordB H' s = 0 := by
    have := (hs_eq 0)
    simp only [Nat.cast_zero, zero_add, add_zero] at this
    rw [this]
    have hmod : ((A - 1) * (B * g) + g) % span U = 1 * g := by
      rw [hqU, hmodgen _ (by nlinarith)]; ring
    obtain ⟨-, b⟩ := wPar ((A - 1) * (B * g) + g) (by omega) (by rw [hqU]; omega)
      (by rw [hmod]; omega)
    rw [hmod] at b
    rw [b]; exact (hnear 1 le_rfl (by omega)).2
  have eN : (((A * B * g : ℕ) : ℤ)) = ((A * (B * g) : ℕ) : ℤ) := by push_cast; ring
  have hEr : winRows bE m = rowsE (univ.image P.xi) m := by
    ext z; rw [mem_winRows]; unfold rowsE; rw [mem_insert, mem_filter, rowsH]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr ⟨h1, by omega, h3⟩, h2⟩
    · rintro (h | ⟨h1 | ⟨h1, -, h3⟩, h2⟩)
      · exact Or.inl h
      · omega
      · exact Or.inr ⟨h1, h2, h3⟩
  have hEc : winCols aE m = colsE (univ.image P.zeta) m := by
    ext z; rw [mem_winCols]; unfold colsE; rw [mem_filter, colsH]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact ⟨Or.inl h, by omega⟩
      · exact ⟨Or.inr ⟨h1, by omega, h3⟩, h2.le⟩
    · rintro ⟨h | ⟨h1, -, h3⟩, h2⟩
      · exact Or.inl h
      · rcases h2.lt_or_eq with h2 | h2
        · exact Or.inr ⟨h1, h2, h3⟩
        · rw [h2, hm0] at h3; omega
  have hFr : winRows bF m = rowsF (univ.image P.xi) s := by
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
  have hFc : winCols aF m = colsF (univ.image P.zeta) s := by
    ext z; rw [mem_winCols]; unfold colsF; rw [mem_insert, mem_image_sub, mem_filter, colsH]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr ⟨by omega, by omega, h3⟩, by omega⟩
    · rintro (h | ⟨h | ⟨h1, h2, h3⟩, h4⟩)
      · exact Or.inl h
      · omega
      · exact Or.inr ⟨by omega, by omega, h3⟩
  -- equal windows give the line factor
  have hfin : winRows bE m ∩ winCols aE m = winRows bF m ∩ winCols aF m →
      NativeLineFactor U := by
    intro hZ
    have hw := words_eq_of_restored_eq hbE hbF hd hZ
    refine nativeLineFactor_of_shift hU hB hg hqU ?_ hnear (fun k h1 h2 => ?_)
    · have := (hsing 0 (by omega)).2
      rw [hf] at this
      simpa using this
    · have hk : (k : ℤ) ∈ Ico 1 m := by rw [mem_Ico]; constructor <;> omega
      obtain ⟨a, b⟩ := hw k hk
      obtain ⟨la, lb⟩ := wLow k h1 (by omega)
      obtain ⟨ha, hb⟩ := wHigh k h1 (by omega)
      change wordA H' k = wordA H' ((k : ℤ) + s) at a
      change wordB H' k = wordB H' ((k : ℤ) + s) at b
      exact ⟨by rw [← ha, ← a, la], by rw [← hb, ← b, lb]⟩
  -- the window data
  subst hm hM hsdef
  have e1 : _ ∪ _ = _ := u1.trans hEr
  have e2 : _ ∪ _ = _ := u2.trans hEc
  have e3 : _ ∪ _ = _ := u3.trans hFr
  have e4 : _ ∪ _ = _ := u4.trans hFc
  refine ⟨⟨n, P, E, U, A, B, g, _, _, _, _, hE, hU, hAB, hBA, hB, hg, hpE, hqU,
    hs.trans hPs, by rw [hH'eq]; exact hPs, hN, S, hint, e1, e2, e3, e4⟩, rfl, rfl,
    hPs.symm, hfin⟩

/-! ### The assembly -/

/-- A parent with a row outer of `B` cells is a translate of `E ∘_∅ Row_B`. -/
theorem schur_parent_row {χ : Chart} (hχ : χ.IsProperLegal) (hk : markKind χ.ω = .empty)
    (hr : IsRowDiagram χ.D) :
    cellSchur χ.parent =
      cellSchur ((emptyMarkH χ.ω.E).compose (rowCells 0 (χ.D.card : ℤ))) := by
  obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow hχ.1 hr
  have e := eq_emptyMarkH_of_markKind hχ hk
  have h2 := hχ.2.1
  generalize χ.D.card = k at hu h2 ⊢
  have hne : (rowCells 0 (k : ℤ)).Nonempty :=
    (isConnectedSkew_rowCells (s := 0) (e := (k : ℤ)) (by omega)).2.1
  unfold Chart.parent
  rw [hu, compose_translate_outer u hne, cellSchur_translate]
  conv_lhs => rw [e]

/-- The near joins of a native whose sample is a row: both words vanish at every `j g`. -/
theorem near_of_sample_row {U : Diagram} (hU : IsConnectedSkew U) {g B : ℕ} (hg : 0 < g)
    (hP : HasPHeights U g 0) (hsB : span (sampleOf U g) = B) (hr : IsRowDiagram (sampleOf U g))
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j < B) :
    wordA U ((j * g : ℕ) : ℤ) = 0 ∧ wordB U ((j * g : ℕ) : ℤ) = 0 := by
  have hs := samples_sampleOf hU (GridFlat.of_hasPHeights hP hg)
  rw [Nat.mul_comm, hs.wordA_eq j h1 (by rw [hsB]; exact h2),
    hs.wordB_eq j h1 (by rw [hsB]; exact h2)]
  exact words_row (k := ((j : ℕ) : ℤ)) hs.conn hr (by exact_mod_cast h1)
    (by rw [hsB]; exact_mod_cast h2)

/-- The near joins after antitransposition, for a native whose sample is a column. -/
theorem near_of_sample_column {U : Diagram} (hU : IsConnectedSkew U) {g B : ℕ} (hg : 0 < g)
    (hP : HasPHeights U g 0) (hsU : span U = B * g) (hsB : span (sampleOf U g) = B)
    (hc : IsColumnDiagram (sampleOf U g)) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < B) :
    wordA (antitranspose U) ((j * g : ℕ) : ℤ) = 0 ∧
      wordB (antitranspose U) ((j * g : ℕ) : ℤ) = 0 := by
  have hs := samples_sampleOf hU (GridFlat.of_hasPHeights hP hg)
  have hjg1 : (1 : ℤ) ≤ ((j * g : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos (by omega) hg
  have hjg2 : ((j * g : ℕ) : ℤ) < span U := by
    rw [hsU]; exact_mod_cast Nat.mul_lt_mul_of_pos_right h2 hg
  rw [wordA_antitranspose hU hjg1 hjg2, wordB_antitranspose hU hjg1 hjg2, Nat.mul_comm,
    hs.wordA_eq j h1 (by rw [hsB]; exact h2), hs.wordB_eq j h1 (by rw [hsB]; exact h2)]
  obtain ⟨a, b⟩ := words_column (k := ((j : ℕ) : ℤ)) hs.conn hc (by exact_mod_cast h1)
    (by rw [hsB]; exact_mod_cast h2)
  rw [a, b]; simp

theorem NativeLineFactor.of_antitranspose {U : Diagram} (h : NativeLineFactor (antitranspose U)) :
    NativeLineFactor U := by
  obtain ⟨B₀, V, B, u, hB₀, hV, hVl, hVB, hB, hu⟩ := h
  refine ⟨antitranspose B₀, antitranspose V, B, atVec u, isConnectedSkew_antitranspose hB₀,
    isConnectedSkew_antitranspose hV, isLine_antitranspose hVl,
    by rw [card_antitranspose]; exact hVB, hB, ?_⟩
  have h1 : U = antitranspose (antitranspose U) := antitranspose_antitranspose.symm
  rw [h1, hu, antitranspose_translate, antitranspose_compose_emptyMarkH hB₀ hV]

/-- **`lem:empty-seams`**, in the form consumed by `prop:empty-exit`. -/
theorem emptySeamsFactors (hRC : RibbonClassification) : EmptySeamsFactors := by
  intro n F H χ χ' c hnd h1 h2
  obtain ⟨A, B, g, hpA, hqB, hAB, hB, hBA, hg⟩ := gcd_data c.q_pos c.q_lt_p hnd
  obtain ⟨μ, -, hDμ, hCμ, hsplit | ⟨hμ1, hor⟩⟩ :=
    seam_outers hRC c hnd h1 h2 hg hpA hqB hAB hB hBA
  · obtain ⟨hμ, sD, sC⟩ := hsplit
    exact Or.inl ⟨A, B, hB, by omega, by rw [hpA, hqB]; ring, sD, sC⟩
  -- `μ = 1`: the data of the two sides
  right
  obtain ⟨-, rA, sA, rB, sB⟩ := seam_schur_eq c hnd h1 h2 hg hpA hqB hAB
  obtain ⟨hPE, hPU⟩ := emptyNatives_hasPHeights c hnd h1 h2 hg hpA hqB hAB
  have hEc : IsConnectedSkew χ.ω.E := hPE.1
  have hUc : IsConnectedSkew χ'.ω.E := hPU.1
  have spE : span χ.ω.E = A * g := by
    rw [span_E_of_isLegalEmpty (isLegalEmpty_of_markKind c.minF.1 h1)]; exact hpA
  have spU : span χ'.ω.E = B * g := by
    rw [span_E_of_isLegalEmpty (isLegalEmpty_of_markKind c.minH.1 h2)]; exact hqB
  have hsch : cellSchur χ.parent = cellSchur χ'.parent := by
    rw [← cellSchur_eq_parent c.minF.2.1, ← cellSchur_eq_parent c.minH.2.1]; exact c.schur
  have hBc : (χ.D.card : ℤ) = (B : ℤ) := by rw [hDμ, hμ1]; push_cast; ring
  have hAc : (χ'.D.card : ℤ) = (A : ℤ) := by rw [hCμ, hμ1]; push_cast; ring
  rcases hor with ⟨hDr, hCr, -, hB₀r⟩ | ⟨hDc, hCc, -, hB₀c⟩
  · -- row orientation
    have hs : cellSchur ((emptyMarkH χ.ω.E).compose (rowCells 0 (B : ℤ))) =
        cellSchur ((emptyMarkH χ'.ω.E).compose (rowCells 0 (A : ℤ))) := by
      rw [← hBc, ← hAc, ← schur_parent_row c.minF.1 h1 hDr, ← schur_parent_row c.minH.1 h2 hCr,
        hsch]
    obtain ⟨d, hdE, hdU, hdP, hd⟩ := window_data_of_rows hEc hUc hAB hBA hB hg spE spU hPU
      (near_of_sample_row hUc hg hPU sB hB₀r) hs
    refine ⟨d, Or.inl ⟨?_, hdE, hdU⟩, hd⟩
    rw [hdP, ← hAc, ← schur_parent_row c.minH.1 h2 hCr, ← cellSchur_eq_parent c.minH.2.1]
  · -- column orientation: antitranspose both charts
    have hDr := isRowDiagram_antitranspose hDc
    have hCr := isRowDiagram_antitranspose hCc
    have hDa := isConnectedSkew_antitranspose c.minF.1.1
    have hCa := isConnectedSkew_antitranspose c.minH.1.1
    have rowAT : ∀ {χ : Chart}, χ.IsProperLegal → markKind χ.ω = .empty →
        IsRowDiagram (antitranspose χ.D) →
        cellSchur (antitranspose χ.parent) = cellSchur ((emptyMarkH (antitranspose χ.ω.E)).compose
          (rowCells 0 (χ.D.card : ℤ))) := by
      intro χ hχ hk hr
      have hE := hχ.2.2.2.1.1
      obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow (isConnectedSkew_antitranspose hχ.1) hr
      rw [card_antitranspose] at hu
      have e := eq_emptyMarkH_of_markKind hχ hk
      have h2 := hχ.2.1
      have hat : antitranspose χ.parent =
          (emptyMarkH (antitranspose χ.ω.E)).compose (antitranspose χ.D) := by
        unfold Chart.parent
        conv_lhs => rw [e]
        exact antitranspose_compose_emptyMarkH hE hχ.1
      rw [hat]
      generalize χ.D.card = k at hu h2 ⊢
      have hne : (rowCells 0 (k : ℤ)).Nonempty :=
        (isConnectedSkew_rowCells (s := 0) (e := (k : ℤ)) (by omega)).2.1
      rw [hu, compose_translate_outer u hne, cellSchur_translate]
    have hs : cellSchur ((emptyMarkH (antitranspose χ.ω.E)).compose (rowCells 0 (B : ℤ))) =
        cellSchur ((emptyMarkH (antitranspose χ'.ω.E)).compose (rowCells 0 (A : ℤ))) := by
      rw [← hBc, ← hAc, ← rowAT c.minF.1 h1 hDr, ← rowAT c.minH.1 h2 hCr,
        cellSchur_antitranspose, cellSchur_antitranspose, hsch]
    obtain ⟨d, hdE, hdU, hdP, hd⟩ := window_data_of_rows (isConnectedSkew_antitranspose hEc)
      (isConnectedSkew_antitranspose hUc) hAB hBA hB hg (by rw [span_antitranspose, spE])
      (by rw [span_antitranspose, spU]) hPU.antitranspose_of
      (near_of_sample_column hUc hg hPU spU sB hB₀c) hs
    refine ⟨d, Or.inr ⟨?_, hdE, hdU⟩, fun hZ => (hd hZ).of_antitranspose⟩
    rw [hdP, ← hAc, ← rowAT c.minH.1 h2 hCr]
    obtain ⟨t, ht⟩ := c.minH.2.1
    rw [ht, antitranspose_translate, cellSchur_translate]

/-- **`prop:empty-exit`.**  The original comparison cannot have two empty marks and nondividing
periods. -/
theorem emptyExit (hRC : RibbonClassification) : EmptyExit :=
  emptyExit_of_factors (emptySeamsFactors hRC)

end SkewRibbonPeriod
