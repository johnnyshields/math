-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/EmptyCycleArith.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/EmptyCycleArith.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/EmptyCycleArith.lean (dependency closure of the cell admission)
import Mathlib

/-!
# Empty residue cycles, coprime case

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section `sec:completion`
(`rt:empty-cycles`), the case `g = 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition

namespace EmptyCycles

/-- The `m`-th multiple of `w` modulo `r`. -/
def mult (r w m : ℕ) : ℕ := (m * w) % r

/-- Every residue class is a multiple of a unit. -/
theorem exists_mult {r w : ℕ} (hcop : Nat.Coprime r w) {i : ℕ} (hi0 : 0 < i) (hir : i < r) :
    ∃ m, 0 < m ∧ m < r ∧ mult r w m = i := by
  have : NeZero r := ⟨by omega⟩
  have hu : IsUnit (w : ZMod r) := (ZMod.isUnit_iff_coprime w r).2 hcop.symm
  obtain ⟨u, hu⟩ := hu
  refine ⟨((↑(u⁻¹ : (ZMod r)ˣ) * (i : ZMod r) : ZMod r)).val, ?_, ZMod.val_lt _, ?_⟩
  · rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]
    intro h
    have h2 : (i : ZMod r) = 0 := by
      have := congrArg (fun x => (u : ZMod r) * x) h
      simpa [← mul_assoc, Units.mul_inv] using this
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact absurd (Nat.le_of_dvd hi0 h2) (by omega)
  · unfold mult
    have : (((((u⁻¹ : (ZMod r)ˣ) : ZMod r) * (i : ZMod r) : ZMod r)).val * w : ℕ) % r = i := by
      rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', ← hu]
      simp only [id]
      rw [mul_right_comm, Units.inv_mul, one_mul]
      exact ZMod.val_cast_of_lt hir
    exact this

theorem mult_injOn {r w : ℕ} (hcop : Nat.Coprime r w) {m n : ℕ} (hm : m < r) (hn : n < r)
    (h : mult r w m = mult r w n) : m = n := by
  unfold mult at h
  have h1 : m * w ≡ n * w [MOD r] := h
  have h2 := Nat.ModEq.cancel_right_of_coprime (c := w) (by simpa [Nat.gcd_comm] using hcop) h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 hm hn

theorem mult_ne_zero {r w : ℕ} (hcop : Nat.Coprime r w) {m : ℕ} (hm0 : 0 < m) (hm : m < r) :
    mult r w m ≠ 0 := by
  intro h
  have : r ∣ m * w := Nat.dvd_of_mod_eq_zero h
  have := (Nat.Coprime.dvd_of_dvd_mul_right hcop this)
  exact absurd (Nat.le_of_dvd hm0 this) (by omega)

theorem mult_succ {r w m : ℕ} (hw : w < r) (hm : 1 ≤ m) :
    (mult r w m + r - w) % r = mult r w (m - 1) := by
  unfold mult
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  try simp only [Nat.add_sub_cancel]
  have : (k + 1) * w = k * w + w := by ring
  rw [this]
  have h3 : ((k * w + w) % r + r - w) % r = (k * w) % r := by
    have : (k * w + w) % r + r - w ≡ k * w + w + r - w [MOD r] := by
      have h := Nat.mod_modEq (k * w + w) r
      have : (k * w + w) % r + r ≡ (k * w + w) + r [MOD r] := Nat.ModEq.add_right _ h
      have hle : w ≤ (k * w + w) % r + r := by omega
      have hle2 : w ≤ k * w + w + r := by omega
      apply Nat.ModEq.add_right_cancel' w
      have e1 : (k * w + w) % r + r - w + w = (k * w + w) % r + r := by omega
      have e2 : k * w + w + r - w + w = (k * w + w) + r := by omega
      rw [e1, e2]
      exact this
    refine this.trans ?_
    have e : k * w + w + r - w = k * w + r := by omega
    rw [e]
    exact (Nat.add_mod_right _ _)
  exact h3

/-- Negation along the cycle of multiples. -/
theorem mult_neg {r w m : ℕ} (hm0 : 0 < m) (hmr : m < r)
    (hne : mult r w m ≠ 0) : mult r w (r - m) = r - mult r w m := by
  have h0 : (m * w + (r - m) * w) % r = 0 := by
    rw [← add_mul, show m + (r - m) = r by omega]; exact Nat.mul_mod_right _ _
  have hlt1 : mult r w m < r := Nat.mod_lt _ (by omega)
  have hlt2 : mult r w (r - m) < r := Nat.mod_lt _ (by omega)
  have h1 : (mult r w m + mult r w (r - m)) % r = 0 := by
    unfold mult; rw [← Nat.add_mod]; exact h0
  have hdvd : r ∣ mult r w m + mult r w (r - m) := Nat.dvd_of_mod_eq_zero h1
  obtain ⟨c, hc⟩ := hdvd
  have hpos : 0 < mult r w m := Nat.pos_of_ne_zero hne
  have : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · nlinarith
  subst this; omega

/-- A down-closed set of positive integers is an initial segment. -/
theorem downClosed_eq_Icc {S : Finset ℕ} (hpos : ∀ m ∈ S, 0 < m)
    (hdown : ∀ m ∈ S, ∀ k, 0 < k → k ≤ m → k ∈ S) : S = Finset.Icc 1 S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hS : S = Finset.Icc 1 (S.max' hne) := by
      ext k
      simp only [Finset.mem_Icc]
      constructor
      · intro hk; exact ⟨hpos k hk, S.le_max' k hk⟩
      · rintro ⟨h1, h2⟩; exact hdown _ (S.max'_mem hne) k h1 h2
    have hc : S.card = S.max' hne := by
      conv_lhs => rw [hS]
      simp
    rw [hc]; exact hS

/-- **`rt:empty-cycles`, coprime case, native sets.**  With `0 < w < r` coprime to `r`, native
sets `I` (rows) and `C` (columns) inside `(0, r)` closed under the two shifts, and of equal
size, are negatives of each other modulo `r`: `I = r - C`. -/
theorem empty_cycles_coprime {r w : ℕ} (hw0 : 0 < w) (hwr : w < r) (hcop : Nat.Coprime r w)
    {I C : Finset ℕ} (hI : ∀ i ∈ I, 0 < i ∧ i < r) (hC : ∀ c ∈ C, 0 < c ∧ c < r)
    (hIs : ∀ i ∈ I, (i + r - w) % r ∈ I ∨ (i + r - w) % r = 0)
    (hCs : ∀ c ∈ C, (c + w) % r ∈ C ∨ (c + w) % r = 0)
    (hcard : I.card = C.card) :
    ∀ i, i ∈ I ↔ (0 < i ∧ i < r ∧ r - i ∈ C) := by
  -- positions of the two sets along the cycle of multiples of `w`
  set S : Finset ℕ := (Finset.Ioo 0 r).filter fun m => mult r w m ∈ I with hSdef
  set T : Finset ℕ := (Finset.Ioo 0 r).filter fun m => mult r w m ∈ C with hTdef
  have hInj : Set.InjOn (mult r w) (Finset.Ioo 0 r : Set ℕ) := fun m hm n hn h =>
    mult_injOn hcop (Finset.mem_Ioo.1 hm).2 (Finset.mem_Ioo.1 hn).2 h
  have hScard : S.card = I.card := by
    refine Finset.card_bij (fun m _ => mult r w m) (fun m hm => (Finset.mem_filter.1 hm).2)
      (fun m hm n hn h => hInj (Finset.mem_filter.1 hm).1 (Finset.mem_filter.1 hn).1 h) ?_
    intro i hi
    obtain ⟨m, hm0, hmr, hm⟩ := exists_mult hcop (hI i hi).1 (hI i hi).2
    exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hm0, hmr⟩, hm ▸ hi⟩, hm⟩
  have hTcard : T.card = C.card := by
    refine Finset.card_bij (fun m _ => mult r w m) (fun m hm => (Finset.mem_filter.1 hm).2)
      (fun m hm n hn h => hInj (Finset.mem_filter.1 hm).1 (Finset.mem_filter.1 hn).1 h) ?_
    intro i hi
    obtain ⟨m, hm0, hmr, hm⟩ := exists_mult hcop (hC i hi).1 (hC i hi).2
    exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hm0, hmr⟩, hm ▸ hi⟩, hm⟩
  -- `S` is down-closed
  have hSdown : ∀ m ∈ S, ∀ k, 0 < k → k ≤ m → k ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm k hk0 hkm
      obtain ⟨hm1, hmI⟩ := Finset.mem_filter.1 hm
      obtain ⟨hm0, hmr⟩ := Finset.mem_Ioo.1 hm1
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · exact hm
      · have hstep := hIs _ hmI
        rw [mult_succ hwr (by omega)] at hstep
        have hne := mult_ne_zero hcop (m := m - 1) (by omega) (by omega)
        have hmem : m - 1 ∈ S := Finset.mem_filter.2
          ⟨Finset.mem_Ioo.2 ⟨by omega, by omega⟩, hstep.resolve_right hne⟩
        exact ih (m - 1) (by omega) hmem k hk0 (by omega)
  -- `T` reflected is down-closed
  set T' : Finset ℕ := T.image (fun m => r - m) with hT'def
  have hT'card : T'.card = C.card := by
    rw [Finset.card_image_of_injOn, hTcard]
    intro a ha b hb h
    have := (Finset.mem_Ioo.1 (Finset.mem_filter.1 ha).1).2
    have := (Finset.mem_Ioo.1 (Finset.mem_filter.1 hb).1).2
    simp only at h; omega
  have hT'pos : ∀ m ∈ T', 0 < m := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    have := (Finset.mem_Ioo.1 (Finset.mem_filter.1 hn).1).2
    omega
  have hT'down : ∀ m ∈ T', ∀ k, 0 < k → k ≤ m → k ∈ T' := by
    intro m hm k hk0 hkm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hn1, hnC⟩ := Finset.mem_filter.1 hn
    obtain ⟨hn0, hnr⟩ := Finset.mem_Ioo.1 hn1
    -- the point `n' = r - k` satisfies `n ≤ n' < r`; climb from `n`
    have key : ∀ d, n + d < r → n + d ∈ T := by
      intro d
      induction d with
      | zero => intro _; simpa using hn
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        obtain ⟨hp1, hpC⟩ := Finset.mem_filter.1 hprev
        have hstep := hCs _ hpC
        have hmul : mult r w (n + d + 1) = (mult r w (n + d) + w) % r := by
          unfold mult
          rw [show (n + d + 1) * w = (n + d) * w + w by ring, Nat.mod_add_mod]
        have hne := mult_ne_zero hcop (m := n + d + 1) (by omega) hd
        rw [← hmul] at hstep
        exact Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨by omega, hd⟩, hstep.resolve_right hne⟩
    refine Finset.mem_image.2 ⟨r - k, ?_, by omega⟩
    have := key (r - k - n) (by omega)
    rwa [show n + (r - k - n) = r - k by omega] at this
  have hSeq := downClosed_eq_Icc (S := S) (fun m hm => (Finset.mem_Ioo.1 (Finset.mem_filter.1 hm).1).1)
    hSdown
  have hT'eq := downClosed_eq_Icc hT'pos hT'down
  have hST : S = T' := by
    rw [hSeq, hT'eq, hScard, hT'card, hcard]
  have fwd : ∀ i ∈ I, r - i ∈ C := by
    intro i hi
    obtain ⟨m, hm0, hmr, hm⟩ := exists_mult hcop (hI i hi).1 (hI i hi).2
    have hmS : m ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hm0, hmr⟩, hm ▸ hi⟩
    rw [hST] at hmS
    obtain ⟨n, hn, hnm⟩ := Finset.mem_image.1 hmS
    obtain ⟨hn1, hnC⟩ := Finset.mem_filter.1 hn
    have hn' : n = r - m := by
      have := (Finset.mem_Ioo.1 hn1).2
      omega
    have hmn : mult r w n = r - i := by
      subst hn'; rw [← hm]; exact mult_neg hm0 hmr (by rw [hm]; exact (hI i hi).1.ne')
    rw [← hmn]; exact hnC
  have himg : I.image (fun i => r - i) = C := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
      exact fwd i hi
    · rw [Finset.card_image_of_injOn, hcard]
      intro a ha b hb h
      have := (hI a ha).2
      have := (hI b hb).2
      simp only at h; omega
  intro i
  constructor
  · intro hi
    exact ⟨(hI i hi).1, (hI i hi).2, fwd i hi⟩
  · rintro ⟨hi0, hir, hiC⟩
    rw [← himg] at hiC
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hiC
    have := (hI j hj).2
    have : j = i := by omega
    exact this ▸ hj

end EmptyCycles

end SkewRibbonRecognition
