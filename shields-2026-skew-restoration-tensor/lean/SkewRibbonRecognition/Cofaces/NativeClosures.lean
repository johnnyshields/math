-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/NativeClosures.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/NativeClosures.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/NativeClosures.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ShiftClasses

/-!
# The native closures at a zero matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:mixed-native`, `ph:zero-matrix`): the case analysis turning
the two coface readers into the two native closures that feed the mixed fold.

The finer inner `J` has span `N = r + v` and mixed flags (`ph:mixed-flags`)
`X_J = X_W ⊔ B_- ⊔ (r + X_W)`, `Y_J = (Y_W ∪ {s}) ⊔ C_- ⊔ (r + (Y_W \ {t}))`, and the source `E`
has span `S = Mr + v`, raising weight `Q = Mr + δ`, the literal copy of `J` in its first and final
windows, and the open mate implications `ph:UM`.  The two readers are

* the row reader of `ph:mixed-native`: an available numerator input `i` (an absent row in `(v, N)`)
  has zero response, and the response is nonzero exactly at an actual row `i - δ`
  (`row_absent_of_zero_response`);
* the column reader of `ph:zero-matrix`: `i ∈ Y_J`, `i > v`, `v < N + δ - i < N` imply
  `i - δ ∈ Y_J` (`zero_matrix_closure_step`).

From them, the native row set `𝓑 = X_J ∩ (0, r)` is carried into itself by `b ↦ b + δ (mod r)` and
every foreign column of `𝓒 = (Y_J ∩ [0, r)) \ {t}` by `c ↦ c - δ (mod r)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

/-- A residue pinned by a congruence and a range. -/
theorem eq_of_modEq_range {r y z : ℤ} (h : y ≡ z [ZMOD r]) (hy0 : 0 ≤ y) (hyr : y < r)
    (hz0 : 0 ≤ z) (hzr : z < r) : y = z := by
  have := h.eq
  rwa [Int.emod_eq_of_lt hy0 hyr, Int.emod_eq_of_lt hz0 hzr] at this

theorem eq_of_modEq_shift {r y z : ℤ} (h : y ≡ z [ZMOD r]) (hy0 : 0 ≤ y) (hyr : y < r)
    (k : ℤ) (hz0 : 0 ≤ z - k * r) (hzr : z - k * r < r) : y = z - k * r :=
  eq_of_modEq_range (h.trans (Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩)) hy0 hyr hz0 hzr

/-- A residue in the class of `x` modulo `gcd(r, δ)` after a shift by `±δ` modulo `r`. -/
theorem mod_gcd_of_shift {r : ℕ} {δ : ℤ} {x y : ℕ} (σ : ℤ) (hσ : σ = δ ∨ σ = -δ)
    (h : (y : ℤ) ≡ x + σ [ZMOD r]) :
    y % Int.gcd (r : ℤ) δ = x % Int.gcd (r : ℤ) δ := by
  have hg1 : (Int.gcd (r : ℤ) δ : ℤ) ∣ r := Int.gcd_dvd_left (r : ℤ) δ
  have hg2 : (Int.gcd (r : ℤ) δ : ℤ) ∣ σ := by
    rcases hσ with rfl | rfl
    · exact Int.gcd_dvd_right _ _
    · exact (Int.gcd_dvd_right _ _).neg_right
  have h1 : (y : ℤ) ≡ x + σ [ZMOD (Int.gcd (r : ℤ) δ : ℤ)] := h.of_dvd hg1
  have h2 : (x : ℤ) + σ ≡ x [ZMOD (Int.gcd (r : ℤ) δ : ℤ)] := by
    have : σ ≡ 0 [ZMOD (Int.gcd (r : ℤ) δ : ℤ)] := Int.modEq_zero_iff_dvd.mpr hg2
    simpa using (Int.ModEq.refl (x : ℤ)).add this
  exact nat_mod_eq_of_modEq (h1.trans h2)

variable {XJ YJ XE YE : Finset ℤ} {𝓑 𝓒 : Finset ℕ} {r v w M t s : ℕ} {δ : ℤ}

/-- **`ph:mixed-native`, the row closure.**  The native row word is carried into itself by
`b ↦ b + δ (mod r)`, for either sign of `δ`. -/
theorem native_rows_shiftClosed (hr : v < r) (hv : 0 < v) (hw : w < r) (hwv : w ≠ v)
    (hδ : δ = (v : ℤ) - w) (hM : 2 ≤ M)
    -- the native row set and the mixed row flags
    (h𝓑 : ∀ x : ℕ, x ∈ 𝓑 ↔ 0 < x ∧ x < r ∧ (x : ℤ) ∈ XJ)
    (hXpos : ∀ x ∈ XJ, 0 < x) (hXtop : ((r + v : ℕ) : ℤ) ∈ XJ)
    (hXhigh : ∀ x : ℤ, 0 ≤ x → x ≤ v → (x ∈ XJ ↔ (r : ℤ) + x ∈ XJ))
    -- the final window of the source and the row mates
    (hXEfinal : ∀ x : ℤ, (v : ℤ) < x → x < (r + v : ℕ) → (((M - 1) * r : ℕ) + x ∈ XE ↔ x ∈ XJ))
    (hmate : ∀ x ∈ XE, 0 < x → x < w → ((M * r : ℕ) : ℤ) + δ + x ∈ XE)
    (hXElow : ∀ x : ℤ, 0 < x → x < r → (x ∈ XE ↔ x ∈ XJ))
    -- the row reader
    (hread : ∀ i : ℤ, (v : ℤ) < i → i < (r + v : ℕ) → 0 < i - δ → i - δ < (r + v : ℕ) →
      i ∉ XJ → i - δ ∉ XJ) :
    ShiftClosedOn 𝓑 r δ (fun _ => True) := by
  intro b hb _ y hyr hy
  obtain ⟨hb0, hbr, hbX⟩ := (h𝓑 b).mp hb
  have hvlt : (v : ℤ) < r := by exact_mod_cast hr
  rw [h𝓑]
  -- a present input in `(v, N)`
  have present : ∀ i : ℤ, (v : ℤ) < i → i < (r + v : ℕ) → 0 < i - δ → i - δ < (r + v : ℕ) →
      i - δ ∈ XJ → i ∈ XJ := by
    intro i h1 h2 h4 h5 h3
    by_contra hi
    exact hread i h1 h2 h4 h5 hi h3
  have hr0 : (r : ℤ) ∉ XJ := by
    intro h
    have := (hXhigh 0 le_rfl (by omega)).mpr (by simpa using h)
    exact absurd (hXpos 0 this) (lt_irrefl _)
  rcases lt_or_gt_of_ne (show δ ≠ 0 by omega) with hneg | hpos
  · -- δ = -k < 0
    rcases lt_trichotomy (b : ℤ) w with hbw | hbw | hbw
    · -- the upper row mate
      have hbXE : (b : ℤ) ∈ XE := (hXElow b (by omega) (by omega)).mpr hbX
      have hm := hmate b hbXE (by omega) hbw
      have e : ((M * r : ℕ) : ℤ) + δ + b = ((M - 1) * r : ℕ) + ((r : ℤ) + b + δ) := by
        have : (M - 1) * r + r = M * r := by
          rw [← Nat.succ_mul]; congr 1; omega
        push_cast [← this]; ring
      rw [e] at hm
      have hin : (r : ℤ) + b + δ ∈ XJ :=
        (hXEfinal _ (by omega) (by push_cast; omega)).mp hm
      by_cases hlow : (b : ℤ) + δ < 0
      · have hy' : (y : ℤ) = r + b + δ := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) (-1) (by omega)
            (by omega)
          linarith
        refine ⟨by omega, hyr, by rw [hy']; exact hin⟩
      · have hy' : (y : ℤ) = b + δ :=
          eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr) (by omega) (by omega)
        have hx : (b : ℤ) + δ ∈ XJ := by
          have := (hXhigh (b + δ) (by omega) (by omega)).mpr (by
            have e2 : (r : ℤ) + (b + δ) = r + b + δ := by ring
            rw [e2]; exact hin)
          exact this
        refine ⟨?_, hyr, by rw [hy']; exact hx⟩
        have := hXpos _ hx
        omega
    · -- b = w: the target is the top phase `v`
      have hy' : (y : ℤ) = v := by
        have := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr) (by omega) (by omega)
        omega
      have hvX : (v : ℤ) ∈ XJ :=
        (hXhigh v (by omega) le_rfl).mpr (by push_cast at hXtop; exact hXtop)
      exact ⟨by omega, hyr, by rw [hy']; exact hvX⟩
    · -- b > w: an absent outside input `b - k` would have nonzero response
      have hy' : (y : ℤ) = b + δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      by_cases hbv : (v : ℤ) < b + δ
      · have := present (b + δ) hbv (by push_cast; omega) (by omega) (by push_cast; omega)
          (by simpa using hbX)
        exact ⟨by omega, hyr, by rw [hy']; exact this⟩
      · -- here `b + δ ≤ v`, so `b ≤ v - δ = w`, contradicting `b > w`
        omega
  · -- δ > 0
    by_cases hbig : (v : ℤ) < b + δ
    · have hlt : (b : ℤ) + δ < (r + v : ℕ) := by push_cast; omega
      have hi := present (b + δ) hbig hlt (by omega) (by push_cast; omega) (by simpa using hbX)
      rcases lt_trichotomy ((b : ℤ) + δ) r with h1 | h1 | h1
      · have hy' : (y : ℤ) = b + δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
          (by omega) h1
        exact ⟨by omega, hyr, by rw [hy']; exact hi⟩
      · exact absurd (h1 ▸ hi) hr0
      · have hy' : (y : ℤ) = b + δ - r := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) 1 (by omega)
            (by push_cast at hlt; omega)
          linarith
        have hx : (b : ℤ) + δ - r ∈ XJ := (hXhigh _ (by omega) (by push_cast at hlt; omega)).mpr
          (by have e : (r : ℤ) + (b + δ - r) = b + δ := by ring
              rw [e]; exact hi)
        exact ⟨by have := hXpos _ hx; omega, hyr, by rw [hy']; exact hx⟩
    · -- the high mark row `r + b`
      have hy' : (y : ℤ) = b + δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      have hrb : (r : ℤ) + b ∈ XJ := (hXhigh b (by omega) (by omega)).mp hbX
      have hi : (r : ℤ) + b + δ ∈ XJ := by
        rcases eq_or_lt_of_le (not_lt.mp hbig) with heq | hlt
        · rw [show (r : ℤ) + b + δ = ((r + v : ℕ) : ℤ) by push_cast; omega]; exact hXtop
        · exact present _ (by omega) (by push_cast; omega) (by omega) (by push_cast; omega)
            (by simpa using hrb)
      have hx : (b : ℤ) + δ ∈ XJ := (hXhigh _ (by omega) (by omega)).mpr
        (by rw [show (r : ℤ) + (b + δ) = r + b + δ by ring]; exact hi)
      exact ⟨by have := hXpos _ hx; omega, hyr, by rw [hy']; exact hx⟩

/-- **`ph:zero-matrix`, the column closure.**  Every column of `𝓒` foreign to the two contacts
`t`, `s` modulo `g = gcd(r, δ)` is carried into `𝓒` by `c ↦ c - δ (mod r)`, for either sign of
`δ`. -/
theorem native_cols_shiftClosed (hr : v < r) (hv : 0 < v) (hw : w < r) (hwv : w ≠ v)
    (hδ : δ = (v : ℤ) - w) (hM : 2 ≤ M) (hts : t < s)
    -- the native column set and the mixed column flags
    (h𝓒 : ∀ x : ℕ, x ∈ 𝓒 ↔ x < r ∧ (x : ℤ) ∈ YJ ∧ x ≠ t)
    (h0 : (0 : ℤ) ∈ YJ)
    (hYhigh : ∀ c : ℤ, 0 ≤ c → c < v →
      ((r : ℤ) + c ∈ YJ ↔ c ∈ YJ ∧ c ≠ t ∧ c ≠ s))
    (hYv : (v : ℤ) ∈ YJ → (v : ℤ) = s)
    -- the windows of the source and the column mates
    (hYElow : ∀ y : ℤ, 0 < y → y < r → (y ∈ YE ↔ y ∈ YJ))
    (hYEfinal : ∀ y : ℤ, (v : ℤ) < y → y < (r + v : ℕ) → (((M - 1) * r : ℕ) + y ∈ YE ↔ y ∈ YJ))
    (hmate : ∀ y ∈ YE, ((M * r : ℕ) : ℤ) + δ < y → y < ((M * r : ℕ) : ℤ) + v →
      y - (((M * r : ℕ) : ℤ) + δ) ∈ YE)
    -- the column reader
    (hread : ∀ i ∈ YJ, (v : ℤ) < i → (v : ℤ) < (r + v : ℕ) + δ - i →
      (r + v : ℕ) + δ - i < (r + v : ℕ) → i - δ ∈ YJ) :
    ShiftClosedOn 𝓒 r (-δ) (fun x => x % Int.gcd (r : ℤ) (-δ) ≠ t % Int.gcd (r : ℤ) (-δ) ∧
      x % Int.gcd (r : ℤ) (-δ) ≠ s % Int.gcd (r : ℤ) (-δ)) := by
  intro c hc hfor y hyr hy
  obtain ⟨hcr, hcY, hct⟩ := (h𝓒 c).mp hc
  have hycls := mod_gcd_of_shift (δ := -δ) (-δ) (Or.inl rfl) hy
  have hyt : y ≠ t := fun h => hfor.1 (by rw [← hycls, h])
  have hys : y ≠ s := fun h => hfor.2 (by rw [← hycls, h])
  have hcs : c ≠ s := fun h => hfor.2 (by rw [h])
  rw [h𝓒]
  refine ⟨hyr, ?_, hyt⟩
  have hfinal_eq : ∀ x : ℤ, ((M - 1) * r : ℕ) + ((r : ℤ) + x) = ((M * r : ℕ) : ℤ) + x := by
    intro x
    have : (M - 1) * r + r = M * r := by rw [← Nat.succ_mul]; congr 1; omega
    push_cast [← this]; ring
  -- a target in the low band `[0, r)` reached through the source
  have viaE : ∀ y' : ℤ, 0 < y' → y' < r → y' ∈ YE → y' ∈ YJ := fun y' h1 h2 h3 =>
    (hYElow y' h1 h2).mp h3
  rcases lt_or_gt_of_ne (show δ ≠ 0 by omega) with hneg | hpos
  · -- δ = -k < 0
    by_cases hcv : (v : ℤ) < c
    · -- a private column
      rcases lt_trichotomy ((c : ℤ) - δ) r with h1 | h1 | h1
      · have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
          (by omega) h1
        rw [hy']
        exact hread c hcY hcv (by push_cast; omega) (by push_cast; omega)
      · have hy' : (y : ℤ) = 0 := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) 1 (by omega) (by omega)
          linarith
        rw [hy']; exact h0
      · -- the last private column `(M - 1) r + c` lies above `Q`
        have hy' : (y : ℤ) = c - δ - r := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) 1 (by omega) (by omega)
          linarith
        have hE : ((M - 1) * r : ℕ) + (c : ℤ) ∈ YE := (hYEfinal c (by omega) (by omega)).mpr hcY
        have hfin : ((M - 1) * r : ℕ) + (c : ℤ) = ((M * r : ℕ) : ℤ) + (c - r) := by
          rw [← hfinal_eq]; ring
        rw [hfin] at hE
        have hm := hmate _ hE (by omega) (by omega)
        rw [show ((M * r : ℕ) : ℤ) + (c - r) - (((M * r : ℕ) : ℤ) + δ) = c - δ - r by ring] at hm
        rw [hy']
        exact viaE _ (by omega) (by omega) hm
    · -- a mark column `c < v`: the final column `M r + c`
      have hcv' : (c : ℤ) < v := by
        rcases eq_or_lt_of_le (not_lt.mp hcv) with h | h
        · exfalso
          have hvY : (v : ℤ) ∈ YJ := by rw [← h]; exact hcY
          have := hYv hvY
          exact hcs (by omega)
        · exact h
      have hrc : (r : ℤ) + c ∈ YJ := (hYhigh c (by omega) hcv').mpr
        ⟨hcY, by exact_mod_cast hct, by exact_mod_cast hcs⟩
      have hE : ((M - 1) * r : ℕ) + ((r : ℤ) + c) ∈ YE :=
        (hYEfinal _ (by omega) (by push_cast; omega)).mpr hrc
      rw [hfinal_eq] at hE
      have hm := hmate _ hE (by omega) (by omega)
      rw [show ((M * r : ℕ) : ℤ) + c - (((M * r : ℕ) : ℤ) + δ) = c - δ by ring] at hm
      have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      rw [hy']
      exact viaE _ (by omega) (by omega) hm
  · -- δ > 0
    by_cases hcv : (v : ℤ) < c
    · -- a private column: the input `i = c`
      have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      rw [hy']
      exact hread c hcY hcv (by push_cast; omega) (by push_cast; omega)
    · have hcv' : (c : ℤ) < v := by
        rcases eq_or_lt_of_le (not_lt.mp hcv) with h | h
        · exfalso
          have hvY : (v : ℤ) ∈ YJ := by rw [← h]; exact hcY
          have := hYv hvY
          exact hcs (by omega)
        · exact h
      rcases lt_trichotomy (c : ℤ) δ with h1 | h1 | h1
      · -- the high input `i = r + c`
        have hrc : (r : ℤ) + c ∈ YJ := (hYhigh c (by omega) hcv').mpr
          ⟨hcY, by exact_mod_cast hct, by exact_mod_cast hcs⟩
        have hy' : (y : ℤ) = r + c - δ := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) (-1) (by omega)
            (by omega)
          linarith
        rw [hy']
        exact hread _ hrc (by omega) (by push_cast; omega) (by push_cast; omega)
      · have hy' : (y : ℤ) = 0 := by
          have := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr) (by omega) (by omega)
          omega
        rw [hy']; exact h0
      · -- the final source column `M r + c` and its open upper mate
        have hrc : (r : ℤ) + c ∈ YJ := (hYhigh c (by omega) hcv').mpr
          ⟨hcY, by exact_mod_cast hct, by exact_mod_cast hcs⟩
        have hE : ((M - 1) * r : ℕ) + ((r : ℤ) + c) ∈ YE :=
          (hYEfinal _ (by omega) (by push_cast; omega)).mpr hrc
        rw [hfinal_eq] at hE
        have hm := hmate _ hE (by omega) (by omega)
        rw [show ((M * r : ℕ) : ℤ) + c - (((M * r : ℕ) : ℤ) + δ) = c - δ by ring] at hm
        have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
          (by omega) (by omega)
        rw [hy']
        exact viaE _ (by omega) (by omega) hm

end SkewRibbonRecognition

namespace SkewRibbonRecognition

/-! ### The ordinary zero matrix (`ph:ordinary-zero`)

The ordinary finer, normalized to case (a), has flags (`ph:ordinary-flags`)
`X_J = (r + X_W) ⊔ B_- ⊔ (X_W \ {s})`, `Y_J = (r + (Y_W \ {t})) ⊔ C_- ⊔ Y_W`.  The native sets are
`𝓑 = X_W ⊔ B_- = (X_J ∩ (0, r)) ∪ {s}` and `𝓒 = Y_W ⊔ C_- = Y_J ∩ [0, r)`.  The row reader is the
available-input test; the column reader is the zero `G` response, which forces `j - δ` to be an
actual column except at the protected intercept `j = r + δ + t`. -/

variable {XJ YJ XE YE : Finset ℤ} {𝓑 𝓒 : Finset ℕ} {r v w M t s : ℕ} {δ : ℤ}

/-- **`ph:ordinary-zero`, the row closure** `(𝓑 \ s) + δ ⊆ 𝓑 (mod r)`. -/
theorem ordinary_rows_shiftClosed (hr : v < r) (hv : 0 < v) (hw : w < r) (hwv : w ≠ v)
    (hδ : δ = (v : ℤ) - w) (hM : 2 ≤ M)
    (h𝓑 : ∀ x : ℕ, x ∈ 𝓑 ↔ 0 < x ∧ x < r ∧ ((x : ℤ) ∈ XJ ∨ x = s)) (hr0 : (r : ℤ) ∉ XJ)
    (hXtop : ((r + v : ℕ) : ℤ) ∈ XJ)
    (hXhigh : ∀ x : ℤ, 0 < x → x ≤ v → ((r : ℤ) + x ∈ XJ ↔ x ∈ XJ ∨ x = s))
    (hXEfinal : ∀ x : ℤ, (v : ℤ) < x → x < (r + v : ℕ) → (((M - 1) * r : ℕ) + x ∈ XE ↔ x ∈ XJ))
    (hmate : ∀ x ∈ XE, 0 < x → x < w → ((M * r : ℕ) : ℤ) + δ + x ∈ XE)
    (hXElow : ∀ x : ℤ, 0 < x → x < r → (x ∈ XE ↔ x ∈ XJ))
    (hsX : (s : ℤ) ∉ XJ)
    (hread : ∀ i : ℤ, (v : ℤ) < i → i < (r + v : ℕ) → 0 < i - δ → i - δ < (r + v : ℕ) →
      i - δ ≠ r + s → i ∉ XJ → i - δ ∉ XJ) :
    ShiftClosedOn 𝓑 r δ (fun x => x ≠ s) := by
  intro b hb hbs y hyr hy
  obtain ⟨hb0, hbr, hbX⟩ := (h𝓑 b).mp hb
  have hbX' : (b : ℤ) ∈ XJ := hbX.resolve_right hbs
  rw [h𝓑]
  have present : ∀ i : ℤ, (v : ℤ) < i → i < (r + v : ℕ) → 0 < i - δ → i - δ < (r + v : ℕ) →
      i - δ ≠ r + s → i - δ ∈ XJ → i ∈ XJ := by
    intro i h1 h2 h4 h5 h6 h3
    by_contra hi
    exact hread i h1 h2 h4 h5 h6 hi h3
  have hvB : (v : ℤ) ∈ XJ ∨ v = s := by
    have := (hXhigh v (by omega) le_rfl).mp (by push_cast at hXtop; exact hXtop)
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (by exact_mod_cast h)
  -- a target `x` in `(0, v]` reached from a present high row `r + x`
  have viaHigh : ∀ x : ℤ, 0 < x → x ≤ v → (r : ℤ) + x ∈ XJ → (y : ℤ) = x →
      0 < y ∧ y < r ∧ ((y : ℤ) ∈ XJ ∨ y = s) := by
    intro x h1 h2 h3 hyx
    refine ⟨by omega, hyr, ?_⟩
    rcases (hXhigh x h1 h2).mp h3 with h | h
    · exact Or.inl (hyx ▸ h)
    · exact Or.inr (by omega)
  rcases lt_or_gt_of_ne (show δ ≠ 0 by omega) with hneg | hpos
  · rcases lt_trichotomy (b : ℤ) w with hbw | hbw | hbw
    · have hbXE : (b : ℤ) ∈ XE := (hXElow b (by omega) (by omega)).mpr hbX'
      have hm := hmate b hbXE (by omega) hbw
      have e : ((M * r : ℕ) : ℤ) + δ + b = ((M - 1) * r : ℕ) + ((r : ℤ) + b + δ) := by
        have : (M - 1) * r + r = M * r := by rw [← Nat.succ_mul]; congr 1; omega
        push_cast [← this]; ring
      rw [e] at hm
      have hin : (r : ℤ) + b + δ ∈ XJ := (hXEfinal _ (by omega) (by push_cast; omega)).mp hm
      by_cases hlow : (b : ℤ) + δ ≤ 0
      · have hrb : (r : ℤ) + b + δ ≠ r := fun h => hr0 (h ▸ hin)
        have hy' : (y : ℤ) = r + b + δ := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) (-1) (by omega)
            (by omega)
          linarith
        exact ⟨by omega, hyr, Or.inl (by rw [hy']; exact hin)⟩
      · have hy' : (y : ℤ) = b + δ :=
          eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr) (by omega) (by omega)
        exact viaHigh (b + δ) (by omega) (by omega)
          (by rw [show (r : ℤ) + (b + δ) = r + b + δ by ring]; exact hin) hy'
    · have hy' : (y : ℤ) = v := by
        have := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr) (by omega) (by omega)
        omega
      refine ⟨by omega, hyr, ?_⟩
      rcases hvB with h | h
      · exact Or.inl (by rw [hy']; exact h)
      · exact Or.inr (by omega)
    · have hy' : (y : ℤ) = b + δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      have := present (b + δ) (by omega) (by push_cast; omega) (by omega) (by push_cast; omega)
        (by omega) (by simpa using hbX')
      exact ⟨by omega, hyr, Or.inl (by rw [hy']; exact this)⟩
  · by_cases hbig : (v : ℤ) < b + δ
    · have hlt : (b : ℤ) + δ < (r + v : ℕ) := by push_cast; omega
      have hi := present (b + δ) hbig hlt (by omega) (by push_cast; omega) (by omega)
        (by simpa using hbX')
      rcases lt_trichotomy ((b : ℤ) + δ) r with h1 | h1 | h1
      · have hy' : (y : ℤ) = b + δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
          (by omega) h1
        exact ⟨by omega, hyr, Or.inl (by rw [hy']; exact hi)⟩
      · exact absurd (h1 ▸ hi) hr0
      · have hy' : (y : ℤ) = b + δ - r := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) 1 (by omega)
            (by push_cast at hlt; omega)
          linarith
        exact viaHigh _ (by omega) (by push_cast at hlt; omega)
          (by rw [show (r : ℤ) + (b + δ - r) = b + δ by ring]; exact hi) hy'
    · have hy' : (y : ℤ) = b + δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      have hbv : (b : ℤ) < v := by omega
      have hrb : (r : ℤ) + b ∈ XJ := (hXhigh b (by omega) hbv.le).mpr (Or.inl hbX')
      have hi : (r : ℤ) + b + δ ∈ XJ := by
        rcases eq_or_lt_of_le (not_lt.mp hbig) with heq | hlt
        · rw [show (r : ℤ) + b + δ = ((r + v : ℕ) : ℤ) by push_cast; omega]; exact hXtop
        · exact present _ (by omega) (by push_cast; omega) (by omega) (by push_cast; omega)
            (fun h => hsX (by
              have : (b : ℤ) = s := by omega
              rw [← this]; exact hbX'))
            (by simpa using hrb)
      exact viaHigh (b + δ) (by omega) (by omega)
        (by rw [show (r : ℤ) + (b + δ) = r + b + δ by ring]; exact hi) hy'

/-- **`ph:ordinary-zero`, the column closure** `(𝓒 \ t) - δ ⊆ 𝓒 (mod r)`. -/
theorem ordinary_cols_shiftClosed (hr : v < r) (hv : 0 < v) (hw : w < r) (hwv : w ≠ v)
    (hδ : δ = (v : ℤ) - w) (hM : 2 ≤ M) (htv : t < v)
    (h𝓒 : ∀ x : ℕ, x ∈ 𝓒 ↔ x < r ∧ (x : ℤ) ∈ YJ)
    (h0 : (0 : ℤ) ∈ YJ) (htY : (t : ℤ) ∈ YJ) (hvY : (v : ℤ) ∉ YJ)
    (hYhigh : ∀ c : ℤ, 0 ≤ c → c < v → ((r : ℤ) + c ∈ YJ ↔ c ∈ YJ ∧ c ≠ t))
    (hYElow : ∀ y : ℤ, 0 < y → y < r → (y ∈ YE ↔ y ∈ YJ))
    (hYEfinal : ∀ y : ℤ, (v : ℤ) < y → y < (r + v : ℕ) → (((M - 1) * r : ℕ) + y ∈ YE ↔ y ∈ YJ))
    (hmate : ∀ y ∈ YE, ((M * r : ℕ) : ℤ) + δ < y → y < ((M * r : ℕ) : ℤ) + v →
      y - (((M * r : ℕ) : ℤ) + δ) ∈ YE)
    (hread : ∀ j ∈ YJ, (v : ℤ) < j → j < (r + v : ℕ) → j ≠ r + t + δ → 0 ≤ j - δ →
      j - δ < (r + v : ℕ) → j - δ ∈ YJ) :
    ShiftClosedOn 𝓒 r (-δ) (fun x => x ≠ t) := by
  intro c hc hct y hyr hy
  obtain ⟨hcr, hcY⟩ := (h𝓒 c).mp hc
  rw [h𝓒]
  refine ⟨hyr, ?_⟩
  have hfinal_eq : ∀ x : ℤ, ((M - 1) * r : ℕ) + ((r : ℤ) + x) = ((M * r : ℕ) : ℤ) + x := by
    intro x
    have : (M - 1) * r + r = M * r := by rw [← Nat.succ_mul]; congr 1; omega
    push_cast [← this]; ring
  have viaE : ∀ y' : ℤ, 0 < y' → y' < r → y' ∈ YE → y' ∈ YJ := fun y' h1 h2 h3 =>
    (hYElow y' h1 h2).mp h3
  have hcv : (c : ℤ) ≠ v := fun h => hvY (h ▸ hcY)
  rcases lt_or_gt_of_ne (show δ ≠ 0 by omega) with hneg | hpos
  · by_cases hcv' : (v : ℤ) < c
    · rcases lt_trichotomy ((c : ℤ) - δ) r with h1 | h1 | h1
      · have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
          (by omega) h1
        rw [hy']
        exact hread c hcY hcv' (by push_cast; omega) (by omega) (by omega) (by push_cast; omega)
      · have hy' : (y : ℤ) = 0 := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) 1 (by omega) (by omega)
          linarith
        rw [hy']; exact h0
      · have hy' : (y : ℤ) = c - δ - r := by
          have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) 1 (by omega) (by omega)
          linarith
        have hE : ((M - 1) * r : ℕ) + (c : ℤ) ∈ YE := (hYEfinal c hcv' (by omega)).mpr hcY
        have hfin : ((M - 1) * r : ℕ) + (c : ℤ) = ((M * r : ℕ) : ℤ) + (c - r) := by
          rw [← hfinal_eq]; ring
        rw [hfin] at hE
        have hm := hmate _ hE (by omega) (by omega)
        rw [show ((M * r : ℕ) : ℤ) + (c - r) - (((M * r : ℕ) : ℤ) + δ) = c - δ - r by ring] at hm
        rw [hy']
        exact viaE _ (by omega) (by omega) hm
    · have hcv'' : (c : ℤ) < v := by omega
      have hrc : (r : ℤ) + c ∈ YJ := (hYhigh c (by omega) hcv'').mpr ⟨hcY, by exact_mod_cast hct⟩
      have hE : ((M - 1) * r : ℕ) + ((r : ℤ) + c) ∈ YE :=
        (hYEfinal _ (by omega) (by push_cast; omega)).mpr hrc
      rw [hfinal_eq] at hE
      have hm := hmate _ hE (by omega) (by omega)
      rw [show ((M * r : ℕ) : ℤ) + c - (((M * r : ℕ) : ℤ) + δ) = c - δ by ring] at hm
      have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      rw [hy']
      exact viaE _ (by omega) (by omega) hm
  · by_cases hcv' : (v : ℤ) < c
    · have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
        (by omega) (by omega)
      rw [hy']
      exact hread c hcY hcv' (by push_cast; omega) (by omega) (by omega) (by push_cast; omega)
    · have hcv'' : (c : ℤ) < v := by omega
      have hrc : (r : ℤ) + c ∈ YJ := (hYhigh c (by omega) hcv'').mpr ⟨hcY, by exact_mod_cast hct⟩
      by_cases hint : (r : ℤ) + c = r + t + δ
      · -- the protected intercept: the required residue is `t`
        have hy' : (y : ℤ) = t := by
          have := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr) (by omega) (by omega)
          omega
        rw [hy']; exact htY
      · have hj := hread _ hrc (by omega) (by push_cast; omega) hint (by omega)
          (by push_cast; omega)
        by_cases hlow : (0 : ℤ) ≤ c - δ
        · have hy' : (y : ℤ) = c - δ := eq_of_modEq_range hy (by omega) (by exact_mod_cast hyr)
            hlow (by omega)
          rw [hy']
          exact ((hYhigh _ hlow (by omega)).mp
            (by rw [show (r : ℤ) + (c - δ) = r + c - δ by ring]; exact hj)).1
        · have hy' : (y : ℤ) = r + c - δ := by
            have := eq_of_modEq_shift hy (by omega) (by exact_mod_cast hyr) (-1) (by omega)
              (by omega)
            linarith
          rw [hy']; exact hj

end SkewRibbonRecognition
