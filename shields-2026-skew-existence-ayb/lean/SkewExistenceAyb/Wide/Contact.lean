/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Across
import SkewExistenceAyb.FullDiagonal.CutWords

/-!
# `eq:transfer-contact` with proper items of any width

`shields-2026-skew-existence-ayb.tex`, `subsec:full-domains` and `subsec:full-ordered`: the
relation at a closing position on the grid, for the entries `domC` read in the smallest domain.

* `read_column_contact`, `read_row_contact`, `placement_contact`: `eq:ordered` in a domain whose
  items neither contain the closing position nor close there.
* `quad_column`: the quadratic terms, the closing position `0` included.
* `contact_domC`: `eq:transfer-contact` for `domC`, at one placement.

**Differs from the paper's route.**  The relation is obtained at each placement by comparison with
the placement whose closing position is `0`, read in the root; it needs no other placement.
-/

namespace SkewExistenceAyb.Wide

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock
  SkewRestorationClock.Words SkewExistenceAyb.FullDiagonal
open PowerSeries (coeff)

variable {g H N N₁ N₂ : ℕ} {F₁ G₁ F₂ G₂ : Diagram} {Φ : ℕ → ZMod g → HField}

/-- The list at the column of the derivative. -/
private theorem column_arm {h : Coequal F₁ G₁ N} (L : Lists h H g Φ) (hN : (N : ZMod g) = 0)
    (hHg : H < g) (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z)
    {s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g) {t : ℕ} (ht : (t : ℤ) = s + H) (tN : t ≤ N)
    (gN : 2 * g ≤ N) {u : ℕ} (hu : u < g) : (h.board H L.reach).arm u (N - t) = -Φ u (s + u) := by
  rcases lt_or_ge (s + u) 0 with c | c
  · have z : (h.board H L.reach).arm u (N - t) = 0 := by
      change armF _ N H u (N - t) = 0
      exact ite_eq_right (by omega)
    have z' : Φ u ((s : ZMod g) + u) = 0 := by
      have := L.blank u (by omega) (s + u) (by omega) c.le
      rwa [Int.cast_add, Int.cast_natCast] at this
    rw [z, z', neg_zero]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = s + u := ⟨(s + u).toNat, by omega⟩
  have cj : (j : ZMod g) = (s : ZMod g) + u := by
    rw [← Int.cast_natCast (R := ZMod g) j, hj, Int.cast_add, Int.cast_natCast]
  have priv : (j : ZMod g) ≠ 0 ∨ u ≠ H := by
    by_cases hu' : u = H
    swap
    · exact Or.inr hu'
    refine Or.inl fun c' => ?_
    rw [← Int.cast_natCast (R := ZMod g) j, hj, hu'] at c'
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 c'
    have := Int.le_of_dvd (by omega) h1
    omega
  have e : j ≤ N := by omega
  rw [(h.board H L.reach).arm_skew (j := j) (by change N - t + j + H = N + u; omega),
    L.board_arms hN u hu j (by omega) e priv, cj]

/-- A sum which lives on an interval of indices is read from an integer first index. -/
private theorem sum_shiftW {p0 : ℤ} {n m : ℕ} {f : ℕ → HField}
    (hf : ∀ p ≤ n, f p ≠ 0 → p0 ≤ p ∧ (p : ℤ) < p0 + m) :
    ∑ p ∈ range (n + 1), f p
      = ∑ u ∈ range m, if 0 ≤ p0 + u ∧ p0 + u ≤ n then f (p0 + u).toNat else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij_ne_zero (fun (u : ℕ) _ _ => (p0 + u).toNat) (fun u hu _ => ?_)
    (fun u hu _ v hv _ e => ?_) (fun p hp h => ?_) fun _ _ _ => rfl
  · rw [mem_filter] at hu
    exact mem_range.2 (by omega)
  · rw [mem_filter] at hu hv
    omega
  · rw [mem_range] at hp
    have := hf p (by omega) h
    have e : (p0 + ((p - p0).toNat : ℕ)).toNat = p := by omega
    refine ⟨((p : ℤ) - p0).toNat, mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega⟩, ?_, e⟩
    rwa [e]

/-- **The quadratic terms of a domain** (`subsec:full-ordered`): at `T ≤ H` they depend on the
two derivative positions only through the profiles, the pad standing for the exponents which do
not fit. -/
theorem quad_column {h : Coequal F₁ G₁ N} (L : Lists h H g Φ) (hN : (N : ZMod g) = 0)
    (two : 2 * g ≤ N) (hHg : H < g)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) {T : ℕ} (hT1 : 1 ≤ T)
    (hTH : T ≤ H) {y s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g) {I J t : ℕ}
    (hI : (I : ℤ) = y + s) (hJ : (J : ℤ) = y + T) (ht : (t : ℤ) = s + H) (IN : I < N)
    (JN : J < N) :
    quadPart (h.board H L.reach).X I (N - J) (N - t)
      = ∑ u ∈ range (H - T + 1), Φ u ((y : ZMod g) + s) * Φ (H - T - u) ((y : ZMod g) - u)
        + ∑ u ∈ range (H - T + 1), (if (u : ℤ) ≤ H + s - T then
            Φ u ((y : ZMod g) + s) * Φ (H - T - u) ((s : ZMod g) + (H - T - u : ℕ)) else 0)
        - ∑ u ∈ range (H - T + 1), (if (u : ℤ) ≤ H + s - T then
            Φ (H - T - u) ((s : ZMod g) + (H - T - u : ℕ)) * Φ u ((y : ZMod g) + T - H + u)
          else 0) := by
  set Bd := h.board H L.reach with hBd
  have nz : ∀ (a b c e : ℕ), Bd.X a b * Bd.X c e ≠ 0 → N ≤ a + b + H ∧ N ≤ c + e + H := by
    intro a b c e hne
    constructor
    · by_contra q
      exact hne (by rw [Bd.reach a b (by change a + b + H < N; omega), zero_mul])
    · by_contra q
      exact hne (by rw [Bd.reach c e (by change c + e + H < N; omega), mul_zero])
  -- the profile at an input, read as an entry when the input fits
  have pro : ∀ (u : ℕ) (x : ℤ), u < H → (u : ℤ) - H ≤ x → x ≤ N → ∀ z : ZMod g,
      (x : ZMod g) = z → (0 ≤ x → ∀ i j : ℕ, (i : ℤ) = x → i + j + H = N + u → Bd.X i j = Φ u z)
        ∧ (x < 0 → Φ u z = 0) := by
    intro u x uH lo xN z hz
    refine ⟨fun x0 i j hi e => ?_, fun x0 => ?_⟩
    swap
    · rw [← hz]
      exact L.blank u uH x lo x0.le
    have zi : (i : ZMod g) = z := by rw [← hz, ← hi, Int.cast_natCast]
    have a := L.board_arms hN u (by omega) i (by omega) (by omega) (Or.inr (by omega))
    rw [← hBd, zi] at a
    rw [← a]
    change _ = armF Bd.X N H u i
    unfold armF
    split_ifs with c
    · rw [show N + u - H - i = j by omega]
    · omega
  -- a profile beyond the end is blank
  have beyond : ∀ (u : ℕ), u < H → (N : ℤ) - H + u < I → Φ u ((y : ZMod g) + s) = 0 := by
    intro u uH c
    have e : (y : ZMod g) + s = (((I : ℤ) - N : ℤ) : ZMod g) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hN, sub_zero, ← Int.cast_natCast I,
        hI, Int.cast_add]
    rw [e]
    exact L.blank u uH _ (by omega) (by omega)
  -- the factor at the column of the derivative
  have col : ∀ v < g, ∀ i : ℕ, (i : ℤ) = s + v → i + (N - t) + H = N + v →
      Bd.X i (N - t) = Φ v ((s : ZMod g) + v) := by
    intro v vg i hi e
    have a := column_arm L hN hHg refl s1 s2 ht (by omega) two vg
    rw [← hBd, Bd.arm_skew (j := i) (by change N - t + i + H = N + v; omega), neg_inj] at a
    rw [← a]
    change _ = armF Bd.X N H v i
    rw [armF, ite_eq_left (by omega), show N + v - H - i = N - t by omega]
  have cy : ∀ u : ℕ, (((y - u : ℤ)) : ZMod g) = (y : ZMod g) - u := fun u => by
    rw [Int.cast_sub, Int.cast_natCast]
  unfold quadPart
  congr 1
  congr 1
  · rw [sum_shiftW (p0 := (N : ℤ) - H - I) (m := H - T + 1)
      (f := fun p => Bd.X I p * Bd.X (N - t - p) (N - J)) fun p hp hne => by
        have := nz _ _ _ _ hne
        omega]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    have A := pro u I (by omega) (by omega) (by omega) ((y : ZMod g) + s)
      (by rw [hI, Int.cast_add])
    have B := pro (H - T - u) (y - u) (by omega) (by omega) (by omega) _ (cy u)
    split_ifs with c
    · rw [A.1 (by omega) I _ rfl (by omega),
        B.1 (by omega) (N - t - ((N : ℤ) - H - I + u).toNat) (N - J) (by omega) (by omega)]
    rcases lt_or_ge (y - u) 0 with n | n
    · rw [B.2 n, mul_zero]
    · rw [beyond u (by omega) (by omega), zero_mul]
  · rw [sum_shiftW (p0 := (N : ℤ) - H - I) (m := H - T + 1)
      (f := fun p => Bd.X I p * Bd.X (N - J - p) (N - t)) fun p hp hne => by
        have := nz _ _ _ _ hne
        omega]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    have A := pro u I (by omega) (by omega) (by omega) ((y : ZMod g) + s)
      (by rw [hI, Int.cast_add])
    by_cases c : (u : ℤ) ≤ H + s - T
    swap
    · rw [ite_eq_right c, ite_eq_right (by omega)]
    rw [ite_eq_left c]
    split_ifs with c'
    · rw [A.1 (by omega) I _ rfl (by omega),
        col (H - T - u) (by omega) (N - J - ((N : ℤ) - H - I + u).toNat) (by omega) (by omega)]
    · rw [beyond u (by omega) (by omega), zero_mul]
  · rw [sum_shiftW (p0 := (J : ℤ) - H) (m := H - T + 1)
      (f := fun p => Bd.X (I - p) (N - t) * Bd.X p (N - J)) fun p hp hne => by
        have := nz _ _ _ _ hne
        omega]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    have A := pro u ((J : ℤ) - H + u) (by omega) (by omega) (by omega)
      ((y : ZMod g) + T - H + u) (by
        rw [Int.cast_add, Int.cast_sub, hJ, Int.cast_add]
        simp only [Int.cast_natCast])
    by_cases c : (u : ℤ) ≤ H + s - T
    swap
    · rw [ite_eq_right c, ite_eq_right (by omega)]
    rw [ite_eq_left c]
    split_ifs with c'
    · rw [col (H - T - u) (by omega) (I - ((J : ℤ) - H + u).toNat) (by omega) (by omega),
        A.1 (by omega) ((J : ℤ) - H + u).toNat (N - J) (by omega) (by omega)]
    · rw [A.2 (by omega), mul_zero]

/-- The board entry of a domain read as an entry of its own word. -/
private theorem domain_ent_nat {h : Coequal F₁ G₁ N} {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') {p q : ℕ} (ql : q ≤ l) :
    (S.pair.board H S.lists.reach).ent p q
      = SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) p (l - q) := by
  rw [S.board_ent, cint, ite_eq_left (by omega)]
  congr 1
  omega

/-- The entry of an item of the domain, away from its opening row and closing column and near
one of its ends. -/
private theorem domain_near [NeZero g] {h : Coequal F₁ G₁ N} {a l d : ℕ}
    {D D' : Diagram} (S : Domain h H g Φ a l D D') {B : ZMod d → HField} (C : Chain H d g B Φ)
    {a' l' p q : ℕ} (W : Wide D g p q a' l') (ap : a' < p) (pq : p < q) (qb : q < a' + l')
    (c : p - a' < g ∨ a' + l' - q < g) :
    domEntry g D S.pair.left p q
      = SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) p (l - q) := by
  obtain ⟨I, hb, gl, -, -⟩ := W
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have e := S.lists.near_end C lz (itemWord_spec S.pair.left I hb) I gl (x := p - a')
    (j := q - a') (by omega) (by omega) (by omega) (by omega)
  rwa [show a' + (p - a') = p by omega, show a' + (q - a') = q by omega] at e

/-- The entries of the first moving family on a column which no proper item wider than `g`
contains or closes at. -/
theorem read_column_contact [NeZero g] {h : Coequal F₁ G₁ N} {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') {J T : ℕ} (J0 : 0 < J) (Jl : J < l)
    (free : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' < J ∧ J ≤ a' + l')) (T1 : 1 ≤ T) (u : ℕ) :
    (S.pair.board H S.lists.reach).ent ((J : ℤ) - T - u) J
      = shifted g h a ((J : ℤ) - T - u) J := by
  rcases lt_or_ge ((J : ℤ) - T - u) 0 with x0 | x0
  · rw [S.shifted_left x0 (by omega) (by omega), S.board_ent]
    exact ite_eq_right (by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = J - T - u := ⟨((J : ℤ) - T - u).toNat, by omega⟩
  rw [← hx]
  have xJ : x < J := by omega
  rw [S.shifted_inside xJ Jl.le, domain_ent_nat S Jl.le]
  refine (domEntry_root S.pair.left S.pair.span_left fun a' l' W => ?_).symm
  obtain ⟨It, hb, gl, ax, Jb⟩ := W
  exact free a' l' It (S.pair.span_left ▸ hb) gl ⟨by omega, Jb⟩

/-- The entries of the second moving family on a row off the grid, the closing position being on
the grid and no proper item wider than `g` containing it or closing there. -/
theorem read_row_contact [NeZero g] {h : Coequal F₁ G₁ N} {a l d : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') {B : ZMod d → HField} (C : Chain H d g B Φ) {I J : ℕ}
    (I0 : 0 < I) (Il : I < l)
    (free : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' < J ∧ J ≤ a' + l'))
    (Ig : ¬g ∣ I) (Jg : g ∣ J) {s : ℤ} {T : ℕ} (T1 : 1 ≤ T) (sT : s - T < g) (sg : -s < g) (Ts : (T
      : ℤ) - s < g)
    (hI : (I : ℤ) = J - T + s) (u : ℕ) :
    (S.pair.board H S.lists.reach).ent I (J + s + u) = shifted g h a I (J + s + u)
      ∨ u < g ∧ (((J : ℤ) + s + u : ℤ) : ZMod g) = 0 := by
  have Ij : (I : ℤ) < J + s + u := by omega
  rcases lt_or_ge (l : ℤ) (J + s + u) with jl | jl
  · refine Or.inl ?_
    rw [S.shifted_right (by omega) jl Ij, S.board_ent]
    exact ite_eq_right (by omega)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = J + s + u := ⟨((J : ℤ) + s + u).toNat, by omega⟩
  rw [← hj]
  have Ij' : I < j := by omega
  have jl' : j ≤ l := by omega
  rw [S.shifted_inside Ij' jl', domain_ent_nat S jl']
  by_cases w : ∃ al : ℕ × ℕ, Wide D g I j al.1 al.2
  swap
  · exact Or.inl (domEntry_root S.pair.left S.pair.span_left
      fun a' l' c => w ⟨(a', l'), c⟩).symm
  obtain ⟨⟨a', l'⟩, W⟩ := w
  have W' := W
  obtain ⟨It, hb, gl, aI, jb⟩ := W'
  dsimp only at aI jb gl It hb
  have a1 := It.one_le
  have lt : a' + l' < l := S.pair.span_left ▸ hb
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have E := itemWord_spec S.pair.left It hb
  obtain ⟨da, dl, two, ν1, μ1, -⟩ := S.lists.wide C lz E It gl
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Ie : I ≠ a' := fun e => Ig (e ▸ da)
  have out := free a' l' It lt gl
  -- a multiple of `g` below another is at least `g` below it
  have gap : ∀ p q : ℕ, g ∣ p → g ∣ q → p < q → p + g ≤ q := fun p q dp dq pq => by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dq dp)
    omega
  rcases eq_or_lt_of_le jb with e | jb'
  swap
  · refine Or.inl (domain_near S C W (by omega) Ij' jb' ?_).symm
    rcases le_or_gt J a' with c | c
    · exact Or.inl (by omega)
    rcases le_or_gt J (a' + l') with c' | c'
    · exact absurd ⟨c, c'⟩ out
    exact Or.inr (by omega)
  -- the closing column of the item
  have Ja : J ≤ a' := by
    rcases le_or_gt J a' with c | c
    · exact c
    rcases le_or_gt J (a' + l') with c' | c'
    · exact absurd ⟨c, c'⟩ out
    have := gap (a' + l') J (Nat.dvd_add da dl) Jg c'
    omega
  by_cases hu : u < g
  · refine Or.inr ⟨hu, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff, e]
    exact Nat.dvd_add da dl
  refine Or.inl ?_
  have far : I - a' < g := by omega
  have own : domEntry g D S.pair.left I j = 0 := by
    rw [domEntry_item S.pair.left Ij' W, show j - a' = l' by omega]
    have := domEntry_closing (g := g) (itemWord_spec S.pair.left It hb).connected (I - a')
    rwa [E.span_eq] at this
  have col : SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) I (l - j) = 0 := by
    have key := E.local_block S.pair.left S.pair.span_left (x := I - a') (y := 0) (by omega)
      (Nat.zero_le _)
    rw [show a' + (I - a') = I by omega, show l - (a' + l' - 0) = l - j by omega] at key
    rw [key]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_range] at hp
    rw [sum_range_one]
    rcases Nat.eq_zero_or_pos p with rfl | p0
    · rw [Nat.sub_zero, ν1 _ (by omega) far, zero_mul, zero_mul]
    have z : SkewExistenceAyb.ent (cM E.connected E.span_eq) p 0 = 0 := by
      have cut : IsCut (itemWord S.pair.left It hb) (l' - 1) := by
        refine ⟨by rw [E.span_eq]; omega, ?_⟩
        have := (closedWord_wordX_wordY E.connected).height_pred
        rwa [E.span_eq] at this
      have := cM_eq_zero_of_cut E.connected E.span_eq cut (i := p) (j := l') (by omega)
        (by omega) le_rfl
      rwa [Nat.sub_self] at this
    rw [z, ite_eq_right (by omega), sub_zero, mul_zero]
  rw [own, col]

/-- **One placement on a closing position of the grid** (`eq:transfer-contact`).  The formula of
`Domain.placement`, the exceptional value on the closing column dropping out once the two entries
of reach `T + H` agree. -/
theorem placement_contact [NeZero g] {h : Coequal F₁ G₁ N} {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') {d : ℕ} {B : ZMod d → HField} (C : Chain H d g B Φ)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) (hHg : H < g)
    {T : ℕ} (hT1 : 1 ≤ T) (hTg : T ≤ g) {y s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g)
    {I J t : ℕ} (hI : (I : ℤ) = y + s) (hJ : (J : ℤ) = y + T) (ht : (t : ℤ) = s + H)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (free : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' < J ∧ J ≤ a' + l'))
    (Ig : (y : ZMod g) + s ≠ 0) (Jg : (y : ZMod g) + T = 0) (Ts : (T : ℤ) - s < g)
    (exc : shifted g h a (y + s) (y + T + s + H)
      = (S.pair.board H S.lists.reach).ent ((s : ℤ) - T) (s + H)) :
    (S.pair.board H S.lists.reach).deriv I (l - J) (l - t)
      = (∑ u ∈ range (g - T + 1),
          ((Φ u ((y : ZMod g) + s) - Φ u (s + u))
              * shifted g h a (y - u) (y + T)
            + (Φ u ((y : ZMod g) + T - H + u) + Φ u (s + u))
              * shifted g h a (y + s) (y + T + s + u)
            - Φ u ((y : ZMod g) + T - H + u)
              * (S.pair.board H S.lists.reach).ent ((s : ℤ) + H - T - u) (s + H)
            - Φ u ((y : ZMod g) + s)
              * (S.pair.board H S.lists.reach).ent ((l : ℤ) - (s + H))
                  ((l : ℤ) - (s + H) + T + u)))
        + quadPart (S.pair.board H S.lists.reach).X I (l - J) (l - t) := by
  set Bd := S.pair.board H S.lists.reach with hBd
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have cI : (I : ZMod g) = (y : ZMod g) + s := by
    rw [← Int.cast_natCast (R := ZMod g) I, hI, Int.cast_add]
  have cJ : (J : ZMod g) = (y : ZMod g) + T := by
    rw [← Int.cast_natCast (R := ZMod g) J, hJ, Int.cast_add, Int.cast_natCast]
  have nI : ¬g ∣ I := fun c => Ig (by rw [← cI]; exact (ZMod.natCast_eq_zero_iff _ _).2 c)
  have zJ : g ∣ J := (ZMod.natCast_eq_zero_iff _ _).1 (cJ.trans Jg)
  have two := S.two
  have O := Bd.ordered_arms (x := y) (T := T) (t := t) (I := I) (J := J) (U := l + g + H + 1)
    (by change (I : ℤ) = y + t - H; omega) hJ (by change I ≤ l; omega) (by change J ≤ l; omega)
    (by omega) (by change t ≤ l; omega) (by change H + l < l + g + H + 1; omega)
  change Bd.deriv I (l - J) (l - t)
    = ∑ u ∈ range (l + g + H + 1), Bd.arms y T t I J u + quadPart Bd.X I (l - J) (l - t) at O
  rw [O]
  congr 1
  -- the entries
  have colA := read_column_contact S J0 Jl free (T := T) hT1
  have rowB := read_row_contact S C I0 Il free nI zJ (s := s) (T := T) hT1 (by omega) (by omega) Ts
    (by omega)
  rw [← hBd, hJ] at colA
  simp only [show ∀ u : ℤ, y + (T : ℤ) - T - u = y - u from fun u => by ring] at colA
  rw [← hBd, hJ, hI] at rowB
  have zl : ∀ x j : ℤ, (l : ℤ) < j → Bd.ent x j = 0 := fun x j c => by
    change cint _ x ((l : ℤ) - j) = 0
    exact ite_eq_right (by omega)
  have zx : ∀ x j : ℤ, x < 0 → Bd.ent x j = 0 := fun x j c => by
    change cint _ x _ = 0
    exact ite_eq_right (by omega)
  have form : ∀ u : ℕ, Bd.arms y T t I J u
      = (Bd.arm u I + Bd.arm u (l - t)) * Bd.ent (y - u) (y + T)
        - (Bd.arm u (l - J) + Bd.arm u (l - t)) * Bd.ent (y + s) (y + T + s + u)
        + Bd.arm u (l - J) * Bd.ent ((s : ℤ) + H - T - u) (s + H)
        - Bd.arm u I * Bd.ent ((l : ℤ) - (s + H)) ((l : ℤ) - (s + H) + T + u) := by
    intro u
    unfold Board.arms
    change (Bd.arm u I + Bd.arm u (l - t)) * Bd.ent (y - u) J
      - (Bd.arm u (l - J) + Bd.arm u (l - t)) * Bd.ent I ((J : ℤ) + t - H + u)
      + Bd.arm u (l - J) * Bd.ent ((t : ℤ) - T - u) t
      - Bd.arm u I * Bd.ent ((l : ℤ) - t) ((l : ℤ) - t + T + u) = _
    rw [ht, hI, hJ, show y + T + (s + H) - H + u = y + T + s + u by ring]
  -- the grades beyond `g - T`
  have high : ∀ u : ℕ, g < u + T → Bd.ent ((s : ℤ) + H - T - u) (s + H) = 0 ∧
      Bd.ent ((l : ℤ) - (s + H)) ((l : ℤ) - (s + H) + T + u) = 0 ∧
      shifted g h a (y - u) (y + T) = 0 ∧ shifted g h a (y + s) (y + T + s + u) = 0 :=
    fun u far => ⟨zx _ _ (by omega), zl _ _ (by omega), shifted_large a (by omega),
      shifted_large a (by omega)⟩
  -- the lists at the grades below `g`
  have low : ∀ u < g, Bd.arms y T t I J u
      = (Φ u ((y : ZMod g) + s) - Φ u (s + u)) * shifted g h a (y - u) (y + T)
        + (Φ u ((y : ZMod g) + T - H + u) + Φ u (s + u))
          * shifted g h a (y + s) (y + T + s + u)
        - Φ u ((y : ZMod g) + T - H + u) * Bd.ent ((s : ℤ) + H - T - u) (s + H)
        - Φ u ((y : ZMod g) + s)
          * Bd.ent ((l : ℤ) - (s + H)) ((l : ℤ) - (s + H) + T + u) := by
    intro u hu
    have col : Bd.arm u (l - t) = -Φ u (s + u) :=
      column_arm S.lists lz hHg refl s1 s2 ht (by omega) two hu
    -- the list at the closing, off the exceptional grade
    have close : u ≠ H → Bd.arm u (l - J) = -Φ u ((y : ZMod g) + T - H + u)
        ∨ Bd.arm u (l - J) = 0 ∧ (l : ℤ) < J + u - H := by
      intro uH
      rcases lt_or_ge (l : ℤ) (J + u - H) with c | c
      · refine Or.inr ⟨?_, c⟩
        change armF Bd.X l H u (l - J) = 0
        unfold armF
        split_ifs with c'
        · exact Bd.X_supp _ _ (by change l < l + u - H - (l - J); omega)
        · rfl
      refine Or.inl ?_
      have cz : (((J : ℤ) - H + u : ℤ) : ZMod g) = (y : ZMod g) + T - H + u := by
        push_cast
        rw [cJ]
      rcases lt_or_ge ((J : ℤ) - H + u) 0 with n | n
      · have z : Bd.arm u (l - J) = 0 := by
          change armF Bd.X l H u (l - J) = 0
          exact ite_eq_right (by omega)
        have z' := S.lists.blank u (by omega) ((J : ℤ) - H + u) (by omega) n.le
        rw [z, ← cz, z', neg_zero]
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = J - H + u := ⟨((J : ℤ) - H + u).toNat, by omega⟩
      have cj : (j : ZMod g) = (y : ZMod g) + T - H + u := by
        rw [← Int.cast_natCast (R := ZMod g) j, hj, cz]
      have priv : (j : ZMod g) ≠ 0 ∨ u ≠ H := Or.inr uH
      rw [Bd.arm_skew (j := j) (by change l - J + j + H = l + u; omega), hBd,
        S.lists.board_arms lz u hu j (by omega) (by omega) priv, cj]
    -- the list at the derivative position
    have open' : Bd.arm u I = Φ u ((y : ZMod g) + s) ∨ Bd.arm u I = 0 ∧ I + H < u := by
      rcases Nat.lt_or_ge (I + H) u with c | c
      · exact Or.inr ⟨Bd.arm_eq_zero (by change H + I < u; omega), c⟩
      refine Or.inl ?_
      rw [hBd, S.lists.board_arms lz u hu I (by omega) (by omega) (Or.inl (by rwa [cI])), cI]
    have P1 : (Bd.arm u I + Bd.arm u (l - t)) * Bd.ent (y - u) (y + T)
        = (Φ u ((y : ZMod g) + s) - Φ u (s + u)) * shifted g h a (y - u) (y + T) := by
      rcases open' with e | ⟨-, c⟩
      swap
      · rw [zx _ _ (by omega), S.shifted_left (by omega) (by omega) (by omega), mul_zero,
          mul_zero]
      rw [e, col, ← sub_eq_add_neg]
      rw [colA u]
    have row : u ≠ H → (Φ u ((y : ZMod g) + T - H + u) + Φ u (s + u))
          * Bd.ent (y + s) (y + T + s + u)
        = (Φ u ((y : ZMod g) + T - H + u) + Φ u (s + u))
          * shifted g h a (y + s) (y + T + s + u) := by
      intro _
      rcases rowB u with r | ⟨-, r⟩
      · rw [r]
      have z : Φ u ((y : ZMod g) + T - H + u) + Φ u (s + u) = 0 := by
        have q : (y : ZMod g) + T + s + u = 0 := by
          have : (((y + T + s + u : ℤ)) : ZMod g) = 0 := r
          push_cast at this
          exact this
        rw [show (y : ZMod g) + T - H + u = (u : ZMod g) - H - (s + u) by
          linear_combination q, refl u hu, neg_add_cancel]
      rw [z, zero_mul, zero_mul]
    have P4 : Bd.arm u I * Bd.ent ((l : ℤ) - (s + H)) ((l : ℤ) - (s + H) + T + u)
        = Φ u ((y : ZMod g) + s)
          * Bd.ent ((l : ℤ) - (s + H)) ((l : ℤ) - (s + H) + T + u) := by
      rcases open' with e | ⟨-, c⟩
      · rw [e]
      rw [zl _ _ (by omega), mul_zero, mul_zero]
    rcases eq_or_ne u H with uH | uH
    · subst u
      have r : Bd.ent (y + s) (y + T + s + H) = shifted g h a (y + s) (y + T + s + H) := by
        rcases rowB H with r | ⟨-, r⟩
        · exact r
        have q : (((y + T + s + H : ℤ)) : ZMod g) = (((s + H : ℤ)) : ZMod g) := by
          push_cast
          linear_combination Jg
        rw [q] at r
        have := Int.le_of_dvd (by omega) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 r)
        omega
      rw [form, P1, col, r, P4, exc,
        show (s : ℤ) + H - T - H = s - T by ring]
      ring
    have P2 : (Bd.arm u (l - J) + Bd.arm u (l - t)) * Bd.ent (y + s) (y + T + s + u)
        = -((Φ u ((y : ZMod g) + T - H + u) + Φ u (s + u))
          * shifted g h a (y + s) (y + T + s + u)) := by
      rcases close uH with e | ⟨-, c⟩
      swap
      · rw [zl _ _ (by omega), S.shifted_right (by omega) (by omega) (by omega), mul_zero,
          mul_zero, neg_zero]
      rw [e, col, ← neg_add, neg_mul, row uH]
    have P3 : Bd.arm u (l - J) * Bd.ent ((s : ℤ) + H - T - u) (s + H)
        = -(Φ u ((y : ZMod g) + T - H + u) * Bd.ent ((s : ℤ) + H - T - u) (s + H)) := by
      rcases close uH with e | ⟨-, c⟩
      · rw [e, neg_mul]
      rw [zx _ _ (by omega), mul_zero, mul_zero]
      simp
    rw [form, P1, P2, P3, P4]
    ring
  have cut : ∑ u ∈ range (l + g + H + 1), Bd.arms y T t I J u
      = ∑ u ∈ range (g - T + 1), Bd.arms y T t I J u := by
    refine (sum_subset (range_mono (by omega)) fun u _ hu => ?_).symm
    rw [mem_range] at hu
    have far : g < u + T := by omega
    obtain ⟨z1, z2, z3, z4⟩ := high u far
    rcases Nat.lt_or_ge u g with c | c
    · rw [low u c, z1, z2, z3, z4]
      simp only [mul_zero, sub_zero, add_zero]
    have a1 : Bd.ent (y - u) (y + T) = 0 := by rw [colA u, z3]
    have a2 : Bd.ent (y + s) (y + T + s + u) = 0 := by
      rcases rowB u with r | ⟨r, -⟩
      · rw [r, z4]
      omega
    rw [form, a1, a2, z1, z2]
    simp only [mul_zero, sub_zero, add_zero]
  rw [cut]
  refine sum_congr rfl fun u hu => low u ?_
  rw [mem_range] at hu
  omega

/-! ### The relation for `domC` -/

/-- A root entry at a reach above `g` which no proper item wider than `g` contains vanishes. -/
private theorem root_far_zero [NeZero g] {h : Coequal F₁ G₁ N} (L : Lists h H g Φ) {x j : ℤ}
    (far : x + g < j)
    (free : ∀ p q : ℕ, (p : ℤ) = x → (q : ℤ) = j → ∀ a l,
      IsPositiveItem (wordX F₁) (wordY F₁) a (a + l) → a + l < N → g < l → a ≤ p →
        ¬q ≤ a + l) :
    (h.board H L.reach).ent x j = 0 := by
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) x ((N : ℤ) - j) = 0
  by_cases c : 0 ≤ x ∧ 0 ≤ (N : ℤ) - j
  swap
  · exact ite_eq_right c
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = x := ⟨x.toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = j := ⟨j.toNat, by omega⟩
  have hN := h.span_left
  rw [cint, ite_eq_left c, show x.toNat = p by omega, show ((N : ℤ) - j).toNat = N - q by omega,
    ← domEntry_root (g := g) h.left hN (x := p) (j := q) fun a l W => ?_]
  · exact domEntry_large h.left (by omega) (by omega)
  obtain ⟨I, hb, gl, ap, qa⟩ := W
  exact free p q hp hq a l I (hN ▸ hb) gl ap qa

/-- A root entry on an interval starting below `g` is `domC`. -/
private theorem root_ent_domC [NeZero g] {h : Coequal F₁ G₁ N} (al : AlignedItems F₁ g)
    (L : Lists h H g Φ) {x j : ℤ} {T : ℕ} (e : j = x + T) (T1 : 1 ≤ T) (xg : x < g) (jN : j ≤ N) :
    (h.board H L.reach).ent x j = domC g N F₁ h.left T x := by
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) x ((N : ℤ) - j) = _
  unfold domC
  by_cases c : 0 ≤ x
  swap
  · rw [cint, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hN := h.span_left
  rw [cint, ite_eq_left (by omega), ite_eq_left (by omega),
    domEntry_root h.left hN fun a l W => ?_]
  · congr 1
    omega
  obtain ⟨I, hb, gl, ax, -⟩ := W
  have a1 := I.one_le
  obtain ⟨ga, -⟩ := al a l I hb gl
  have := Nat.le_of_dvd (by omega) ga
  omega

/-- **`eq:transfer-contact` for `domC`**, items of any width, at one placement: a closing
position `y + T` on the grid, once the second-row entries agree with those of the interval
starting at `s - T`. -/
theorem contact_domC_at [NeZero g] {h : Coequal F₁ G₁ N} (L : Lists h H g Φ) {d : ℕ}
    {B : ZMod d → HField} (C : Chain H d g B Φ)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) (hN : g ∣ N)
    {T : ℕ} (hT1 : 1 ≤ T) (hTg : T ≤ g) {y s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g)
    (iy : 0 < y + s ∧ y + s < N ∧ 0 < y + T ∧ y + T < N)
    (two : 2 * g ≤ N) (start : (y : ZMod g) + s ≠ 0)
    (stop : (y : ZMod g) + T = 0)
    (exc : domC g N F₁ h.left (T + H) (y + s) = domC g N F₁ h.left (T + H) (s - T))
    (trans : ∀ u ≤ g - T, 0 < s + u → Φ u ((u : ZMod g) - H) + Φ u (s + u) ≠ 0 →
      domC g N F₁ h.left (T + u) (y + s) = domC g N F₁ h.left (T + u) (s - T)) :
    ∑ u ∈ range (g - T + 1),
      (Φ u ((y : ZMod g) + s) - Φ u (s + u)) * domC g N F₁ h.left (T + u) (y - u) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg : H < g := lt_of_lt_of_le C.lt (Nat.le_of_dvd g0 C.dvd)
  have al := L.alignedItems C hN
  have lzN : (N : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hN
  by_cases zero : ∀ u ∈ range (g - T + 1), domC g N F₁ h.left (T + u) (y - u) = 0
  · exact sum_eq_zero fun u hu => by rw [zero u hu, mul_zero]
  push Not at zero
  obtain ⟨u₀, hu₀, nz⟩ := zero
  rw [mem_range] at hu₀
  -- the multipliers vanish when the two derivative positions are far apart
  by_cases far : s - T ≤ -g
  · refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    have uH : u < H := by omega
    have z1 : Φ u ((s : ZMod g) + u) = 0 := by
      have := L.blank u uH (s + u) (by omega) (by omega)
      rwa [Int.cast_add, Int.cast_natCast] at this
    have z2 : Φ u ((y : ZMod g) + s) = 0 := by
      have e : (y : ZMod g) + s = (((s - T + g : ℤ)) : ZMod g) := by
        push_cast
        rw [ZMod.natCast_self]
        linear_combination stop
      rw [e]
      exact L.blank u uH _ (by omega) (by omega)
    rw [z1, z2, sub_self, zero_mul]
  have Ts : (T : ℤ) - s < g := by omega
  obtain ⟨I, hI⟩ : ∃ I : ℕ, (I : ℤ) = y + s := ⟨(y + s).toNat, by omega⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℤ) = y + T := ⟨(y + T).toNat, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = s + H := ⟨(s + H).toNat, by omega⟩
  have cI : (I : ZMod g) = (y : ZMod g) + s := by
    rw [← Int.cast_natCast (R := ZMod g) I, hI, Int.cast_add]
  have gJ : g ∣ J := (ZMod.natCast_eq_zero_iff _ _).1 (by
    rw [← Int.cast_natCast (R := ZMod g) J, hJ, Int.cast_add, Int.cast_natCast]
    exact stop)
  obtain ⟨a, l, D, D', S, ⟨i1, i2⟩, ⟨j1, j2⟩, small⟩ :=
    exists_domain (I := I) (J := J) L C hN two (by omega) (by omega) (by omega) (by omega)
  have az : (a : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_offset
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have gJ' : g ∣ J - a := Nat.dvd_sub gJ S.dvd_offset
  have gap : ∀ p q : ℕ, g ∣ p → g ∣ q → p < q → p + g ≤ q := fun p q dp dq pq => by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dq dp)
    omega
  -- no proper item of the domain contains the closing position or closes there
  have free : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' < J - a ∧ J - a ≤ a' + l') := by
    rintro a' l' It lt gl ⟨c1, c2⟩
    have hb : a' + l' < span D := S.pair.span_left ▸ lt
    have E := itemWord_spec S.pair.left It hb
    obtain ⟨da, dl, two', -⟩ := S.lists.wide C lz E It gl
    have low := gap a' (J - a) da gJ' c1
    rcases lt_or_eq_of_le c2 with c | c
    · have up := gap (J - a) (a' + l') gJ' (Nat.dvd_add da dl) c
      exact small a' l' It lt gl ⟨⟨by omega, by omega⟩, c1, c⟩
    -- the entries closing with the item are zero
    refine nz ?_
    unfold domC
    split_ifs with v
    swap
    · rfl
    have W : Wide D g (J - a - (T + u₀)) (J - a) a' l' := ⟨It, hb, gl, by omega, by omega⟩
    rw [show (y - u₀).toNat = a + (J - a - (T + u₀)) by omega,
      show a + (J - a - (T + u₀)) + (T + u₀) = a + (J - a) by omega,
      S.inside _ _ (by omega) (by omega), domEntry_item S.pair.left (by omega) W,
      show J - a - a' = l' by omega]
    have := domEntry_closing (g := g) E.connected (J - a - (T + u₀) - a')
    rwa [E.span_eq] at this
  have ya : (((y - a : ℤ)) : ZMod g) = (y : ZMod g) := by
    rw [Int.cast_sub, Int.cast_natCast, az, sub_zero]
  -- the entries of the second family at the placement
  have second : ∀ u : ℕ, shifted g h a (y - a + s) (y - a + T + s + u)
      = domC g N F₁ h.left (T + u) (y + s) := by
    intro u
    unfold shifted domC
    rw [show (a : ℤ) + (y - a + s) = y + s by ring,
      show (a : ℤ) + (y - a + T + s + u) = y + s + (T + u : ℕ) by push_cast; ring]
    split_ifs with c
    · congr 1
      omega
    · rfl
  -- the reference entries in the root
  have ref : ∀ u : ℕ, u ≤ g - T →
      (h.board H L.reach).ent ((s : ℤ) - T) (s + u) = domC g N F₁ h.left (T + u) (s - T) :=
    fun u hu => root_ent_domC al L (by push_cast; ring) (by omega) (by omega) (by omega)
  have excS : shifted g h a (y - a + s) (y - a + T + s + H)
      = (S.pair.board H S.lists.reach).ent ((s : ℤ) - T) (s + H) := by
    rw [second H, exc]
    by_cases c : T + H ≤ g
    · rw [S.opening_strip L C hN (x := (s : ℤ) - T) (j := s + H) (by omega) s2, ref H (by omega)]
    have z : domC g N F₁ h.left (T + H) (s - T) = 0 := by
      unfold domC
      exact ite_eq_right (by omega)
    rw [z, S.board_ent]
    exact (ite_eq_right (by omega)).symm
  have P := placement_contact S C refl Hg hT1 hTg (y := y - a) s1 s2 (I := I - a) (J := J - a)
    (t := t) (by omega) (by omega) ht (by omega) (by omega) (by omega) (by omega) free
    (by rwa [ya]) (by rwa [ya]) Ts excS
  rw [ya] at P
  have c3 : ∀ u : ℕ, (S.pair.board H S.lists.reach).ent ((s : ℤ) + H - T - u) (s + H)
      = (h.board H L.reach).ent ((s : ℤ) + H - T - u) (s + H) := fun u =>
    S.opening_strip L C hN (by omega) s2
  have c4 : ∀ u : ℕ, (S.pair.board H S.lists.reach).ent ((l : ℤ) - (s + H))
        ((l : ℤ) - (s + H) + T + u)
      = (h.board H L.reach).ent ((N : ℤ) - (s + H)) ((N : ℤ) - (s + H - T - u)) := fun u => by
    have := S.closing_strip L C hN (p := (s : ℤ) + H) (k := s + H - T - u) (by omega) s2
    rwa [show (l : ℤ) - (s + H - T - u) = (l : ℤ) - (s + H) + T + u by ring] at this
  have c1 : ∀ u : ℕ, shifted g h a (y - a - u) (y - a + T)
      = domC g N F₁ h.left (T + u) (y - u) := by
    intro u
    unfold shifted domC
    rw [show (a : ℤ) + (y - a - u) = y - u by ring,
      show (a : ℤ) + (y - a + T) = y - u + (T + u : ℕ) by push_cast; ring]
    split_ifs with c
    · congr 1
      omega
    · rfl
  simp only [c1, second, c3, c4] at P
  -- the profiles below the reach are blank
  have pad : ∀ u < H, ∀ z : ℤ, (u : ℤ) - H ≤ z → z ≤ 0 → Φ u z = 0 := L.blank
  have cs : ∀ u : ℕ, (((s + u : ℤ)) : ZMod g) = (s : ZMod g) + u := fun u => by
    rw [Int.cast_add, Int.cast_natCast]
  have cuH : ∀ u : ℕ, (((u - H : ℤ)) : ZMod g) = (u : ZMod g) - H := fun u => by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have cyT : ∀ u : ℕ, (y : ZMod g) + T - H + u = (u : ZMod g) - H := fun u => by
    linear_combination stop
  have csT : (y : ZMod g) + s = (((s - T : ℤ)) : ZMod g) := by
    rw [Int.cast_sub, Int.cast_natCast]
    linear_combination stop
  -- the second family is that of the reference
  have same : ∀ u ∈ range (g - T + 1),
      (Φ u ((u : ZMod g) - H) + Φ u (s + u))
        * (domC g N F₁ h.left (T + u) (y + s) - domC g N F₁ h.left (T + u) (s - T)) = 0 := by
    intro u hu
    rw [mem_range] at hu
    rcases eq_or_ne u H with rfl | uH
    · simp only [exc, sub_self, mul_zero]
    rcases le_or_gt (s + u) 0 with c | c
    · have uH' : u < H := by omega
      have z1 := pad u uH' (u - H) le_rfl (by omega)
      have z2 := pad u uH' (s + u) (by omega) c
      rw [cuH] at z1
      rw [cs] at z2
      rw [z1, z2, add_zero, zero_mul]
    by_cases z : Φ u ((u : ZMod g) - H) + Φ u (s + u) = 0
    · rw [z, zero_mul]
    rw [trans u (by omega) c z, sub_self, mul_zero]
  have J' : ((J - a : ℕ) : ℤ) = y - a + T := by omega
  -- the quadratic terms
  have qz : s < T → quadPart (S.pair.board H S.lists.reach).X (I - a) (l - (J - a)) (l - t)
      = 0 := by
    intro sT
    rcases le_or_gt T H with c | c
    swap
    · refine (S.pair.board H S.lists.reach).quadPart_eq_zero ?_
      have := S.two
      change I - a + (l - (J - a)) + (l - t) + 2 * H < 2 * l
      omega
    rw [quad_column S.lists lz S.two Hg refl hT1 c (y := y - a) s1 s2 (I := I - a)
      (J := J - a) (t := t) (by omega) J' ht (by omega) (by omega), ya]
    have z1 : ∀ u ∈ range (H - T + 1),
        Φ u ((y : ZMod g) + s) * Φ (H - T - u) ((y : ZMod g) - u) = 0 := by
      intro u hu
      rw [mem_range] at hu
      have := pad (H - T - u) (by omega) (((H - T - u : ℕ) : ℤ) - H) le_rfl (by omega)
      rw [cuH] at this
      rw [show (y : ZMod g) - u = ((H - T - u : ℕ) : ZMod g) - H by
        rw [Nat.cast_sub (by omega), Nat.cast_sub c]
        linear_combination stop, this, mul_zero]
    have z2 : ∀ u ∈ range (H - T + 1), (if (u : ℤ) ≤ H + s - T then
        Φ u ((y : ZMod g) + s) * Φ (H - T - u) ((s : ZMod g) + (H - T - u : ℕ)) else 0) = 0 := by
      intro u hu
      split_ifs with q
      swap
      · rfl
      rw [csT, pad u (by omega) (s - T) (by omega) (by omega), zero_mul]
    have z3 : ∀ u ∈ range (H - T + 1), (if (u : ℤ) ≤ H + s - T then
        Φ (H - T - u) ((s : ZMod g) + (H - T - u : ℕ)) * Φ u ((y : ZMod g) + T - H + u)
          else 0) = 0 := by
      intro u hu
      rw [mem_range] at hu
      split_ifs with q
      swap
      · rfl
      have := pad u (by omega) (u - H) le_rfl (by omega)
      rw [cuH] at this
      rw [cyT, this, mul_zero]
    rw [sum_eq_zero z1, sum_eq_zero z2, sum_eq_zero z3, add_zero, sub_zero]
  -- the reference identity
  have key : ∑ u ∈ range (g - T + 1),
      ((Φ u ((y : ZMod g) + s) - Φ u (s + u)) * domC g N F₁ h.left (T + u) (y - u)
        + (Φ u ((u : ZMod g) - H) + Φ u (s + u))
          * (domC g N F₁ h.left (T + u) (y + s) - domC g N F₁ h.left (T + u) (s - T))) = 0 := by
    simp only [cyT] at P
    rcases lt_or_ge s T with sT | sT
    · -- the derivative vanishes, and so does the reference
      have val : SkewExistenceAyb.ent S.pair.xM (I - a) (l - (J - a)) = 0 := by
        rcases lt_or_ge t T with c | c
        · exact S.lists.reach _ _ (by omega)
        have arm : (S.pair.board H S.lists.reach).arm (t - T) (I - a)
            = SkewExistenceAyb.ent S.pair.xM (I - a) (l - (J - a)) := by
          change armF (SkewExistenceAyb.ent S.pair.xM) l H (t - T) (I - a) = _
          rw [armF, ite_eq_left (by omega),
            show l + (t - T) - H - (I - a) = l - (J - a) by omega]
        have ce : ((I - a : ℕ) : ZMod g) = (y : ZMod g) + s := by
          rw [Nat.cast_sub i1.le, az, sub_zero, cI]
        rw [← arm, S.lists.board_arms lz (t - T) (by omega) (I - a) (by omega) (by omega)
          (Or.inl (by rwa [ce])), ce, csT]
        exact pad (t - T) (by omega) (s - T) (by omega) (by omega)
      rw [S.pair.board_deriv_zero S.lists.reach val, qz sT, add_zero] at P
      refine Eq.trans (sum_congr rfl fun u hu => ?_) P.symm
      have hu' := hu
      rw [mem_range] at hu'
      have rz : domC g N F₁ h.left (T + u) (s - T) = 0 := by
        unfold domC
        exact ite_eq_right (by omega)
      have f1 : Φ u ((u : ZMod g) - H)
          * (h.board H L.reach).ent ((s : ℤ) + H - T - u) (s + H) = 0 := by
        rcases lt_or_ge u H with c | c
        · have := pad u c (u - H) le_rfl (by omega)
          rw [cuH] at this
          rw [this, zero_mul]
        have : (h.board H L.reach).ent ((s : ℤ) + H - T - u) (s + H) = 0 :=
          ite_eq_right (by omega)
        rw [this, mul_zero]
      have f2 : Φ u ((y : ZMod g) + s)
          * (h.board H L.reach).ent ((N : ℤ) - (s + H)) ((N : ℤ) - (s + H - T - u)) = 0 := by
        rcases lt_or_ge (s + H) (T + u) with c | c
        · have : (h.board H L.reach).ent ((N : ℤ) - (s + H)) ((N : ℤ) - (s + H - T - u)) = 0 := by
            change cint _ _ ((N : ℤ) - (N - (s + H - T - u))) = 0
            exact ite_eq_right (by omega)
          rw [this, mul_zero]
        rw [csT, pad u (by omega) (s - T) (by omega) (by omega), zero_mul]
      rw [rz, f1, f2, sub_zero, sub_zero, sub_zero]
    · -- compare with the placement closing at `0`
      obtain ⟨I₀, hI₀⟩ : ∃ I : ℕ, (I : ℤ) = s - T := ⟨(s - T).toNat, by omega⟩
      set Bd := h.board H L.reach with hBd
      have cI₀ : (I₀ : ZMod g) = (y : ZMod g) + s := by
        rw [← Int.cast_natCast (R := ZMod g) I₀, hI₀, csT]
      have O := Bd.ordered_arms (x := -(T : ℤ)) (T := T) (t := t) (I := I₀) (J := 0)
        (U := N + g + H + 1) (by change (I₀ : ℤ) = -(T : ℤ) + t - H; omega) (by omega)
        (by change I₀ ≤ N; omega) (by change 0 ≤ N; omega) (by omega) (by change t ≤ N; omega)
        (by change H + N < N + g + H + 1; omega)
      change Bd.deriv I₀ (N - 0) (N - t)
        = ∑ u ∈ range (N + g + H + 1), Bd.arms (-(T : ℤ)) T t I₀ 0 u
          + quadPart Bd.X I₀ (N - 0) (N - t) at O
      -- the two derivatives and the two quadratic parts agree
      have hderiv : (S.pair.board H S.lists.reach).deriv (I - a) (l - (J - a)) (l - t)
          = Bd.deriv I₀ (N - 0) (N - t) := by
        have two₁ := S.two
        have val : ∀ (l' : ℕ) (D₁ D₁' : Diagram) (h' : Coequal D₁ D₁' l') (L' : Lists h' H g Φ)
            (I' J' : ℕ), g ∣ l' → I' < l' → J' < l' → (I' : ℤ) + T = J' + s →
            (I' : ZMod g) = (y : ZMod g) + s → T ≤ t →
            SkewExistenceAyb.ent h'.xM I' (l' - J') = Φ (t - T) ((y : ZMod g) + s) := by
          intro l' D₁ D₁' h' L' I' J' dl h3 h4 e c tT
          have lz' : (l' : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dl
          have arm : (h'.board H L'.reach).arm (t - T) I'
              = SkewExistenceAyb.ent h'.xM I' (l' - J') := by
            change armF (SkewExistenceAyb.ent h'.xM) l' H (t - T) I' = _
            rw [armF, ite_eq_left (by omega), show l' + (t - T) - H - I' = l' - J' by omega]
          rw [← arm, L'.board_arms lz' (t - T) (by omega) I' (by omega) (by omega)
            (Or.inl (by rwa [c])), c]
        have ce : ((I - a : ℕ) : ZMod g) = (y : ZMod g) + s := by
          rw [Nat.cast_sub i1.le, az, sub_zero, cI]
        refine deriv_eq_deriv S.pair h S.lists.reach L.reach (L := g + (t - T) + 1)
          (by omega) (by omega) (by omega) (by omega) ?_ (fun n hn => ?_) (fun m hm => ?_)
        · rcases Nat.lt_or_ge t T with c | c
          · rw [S.lists.reach _ _ (by omega), L.reach _ _ (by omega)]
          rw [val l D D' S.pair S.lists (I - a) (J - a) S.dvd_span (by omega) (by omega)
              (by omega) ce c,
            val N F₁ G₁ h L I₀ 0 hN (by omega) (by omega) (by omega) cI₀ c]
        · rcases Nat.lt_or_ge t T with c | c
          · rw [S.lists.reach _ _ (by omega)]
            exact map_zero (dhHom _)
          rw [val l D D' S.pair S.lists (I - a) (J - a) S.dvd_span (by omega) (by omega)
              (by omega) ce c]
          exact L.letters C hN two (by omega) _ (Or.inl start) _ (by
            change g + (t - T) < (n.toPNat' : ℕ)
            rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
            omega)
        · rw [S.weights m (by omega)]
      have hquad : quadPart (S.pair.board H S.lists.reach).X (I - a) (l - (J - a)) (l - t)
          = quadPart Bd.X I₀ (N - 0) (N - t) := by
        rcases le_or_gt T H with c | c
        · rw [quad_column S.lists lz S.two Hg refl hT1 c (y := y - a) s1 s2 (I := I - a)
              (J := J - a) (t := t) (by omega) J' ht (by omega) (by omega),
            quad_column L lzN two Hg refl hT1 c (y := -(T : ℤ)) s1 s2 (I := I₀) (J := 0)
              (t := t) (by omega) (by omega) ht (by omega) (by omega), ya]
          have e : ((-(T : ℤ) : ℤ) : ZMod g) = (y : ZMod g) := by
            rw [Int.cast_neg, Int.cast_natCast]
            linear_combination -stop
          rw [e]
        rw [(S.pair.board H S.lists.reach).quadPart_eq_zero (by
            have := S.two
            change I - a + (l - (J - a)) + (l - t) + 2 * H < 2 * l
            omega),
          Bd.quadPart_eq_zero (by change I₀ + (N - 0) + (N - t) + 2 * H < 2 * N; omega)]
      -- the entries of the reference
      have free0 : ∀ x j : ℤ, x < g → x + g < j → Bd.ent x j = 0 := fun x j xg far' =>
        root_far_zero L far' fun p q hp hq a' l' It _ gl ap _ => by
          have a1 := It.one_le
          obtain ⟨ga, -⟩ := al a' l' It (by
            have := h.span_left
            omega) gl
          have := Nat.le_of_dvd (by omega) ga
          omega
      have freeN : ∀ x j : ℤ, (N : ℤ) - g < j → x + g < j → Bd.ent x j = 0 := fun x j jg far' =>
        root_far_zero L far' fun p q hp hq a' l' It lt gl _ qa => by
          obtain ⟨ga, gl'⟩ := al a' l' It (by rw [h.span_left]; exact lt) gl
          have := gap (a' + l') N (Nat.dvd_add ga gl') hN lt
          omega
      have xneg : ∀ x j : ℤ, x < 0 → Bd.ent x j = 0 := fun x j c => by
        change cint _ x _ = 0
        exact ite_eq_right (by omega)
      have jbig : ∀ x j : ℤ, (N : ℤ) < j → Bd.ent x j = 0 := fun x j c => by
        change cint _ x ((N : ℤ) - j) = 0
        exact ite_eq_right (by omega)
      have refsum : ∑ u ∈ range (N + g + H + 1), Bd.arms (-(T : ℤ)) T t I₀ 0 u
          = ∑ u ∈ range (g - T + 1), Bd.arms (-(T : ℤ)) T t I₀ 0 u := by
        refine (sum_subset (range_mono (by omega)) fun u _ hu => ?_).symm
        rw [mem_range] at hu
        have e1 : Bd.ent (-(T : ℤ) - u) ((0 : ℕ) : ℤ) = 0 := xneg _ _ (by omega)
        have e2 : Bd.ent (I₀ : ℤ) (((0 : ℕ) : ℤ) + t - Bd.e + u) = 0 := by
          change Bd.ent (I₀ : ℤ) (((0 : ℕ) : ℤ) + t - H + u) = 0
          exact free0 _ _ (by omega) (by omega)
        have e3 : Bd.ent ((t : ℤ) - T - u) t = 0 := by
          rcases lt_or_ge ((t : ℤ) - T - u) 0 with c | c
          · exact xneg _ _ c
          exact free0 _ _ (by omega) (by omega)
        have e4 : Bd.ent ((Bd.l : ℤ) - t) ((Bd.l : ℤ) - t + T + u) = 0 := by
          change Bd.ent ((N : ℤ) - t) ((N : ℤ) - t + T + u) = 0
          rcases lt_or_ge (N : ℤ) ((N : ℤ) - t + T + u) with c | c
          · exact jbig _ _ c
          exact freeN _ _ (by omega) (by omega)
        unfold Board.arms
        rw [e1, e2, e3, e4]
        ring
      have term : ∀ u ∈ range (g - T + 1), Bd.arms (-(T : ℤ)) T t I₀ 0 u
          = (Φ u ((u : ZMod g) - H) + Φ u (s + u)) * domC g N F₁ h.left (T + u) (s - T)
            - Φ u ((u : ZMod g) - H) * Bd.ent ((s : ℤ) + H - T - u) (s + H)
            - Φ u ((y : ZMod g) + s)
              * Bd.ent ((N : ℤ) - (s + H)) ((N : ℤ) - (s + H - T - u)) := by
        intro u hu
        rw [mem_range] at hu
        have ug : u < g := by omega
        have col : Bd.arm u (N - t) = -Φ u (s + u) :=
          column_arm L lzN Hg refl s1 s2 ht (by omega) two ug
        have r1 : Bd.ent (I₀ : ℤ) (((0 : ℕ) : ℤ) + t - Bd.e + u)
            = domC g N F₁ h.left (T + u) (s - T) := by
          change Bd.ent (I₀ : ℤ) (((0 : ℕ) : ℤ) + t - H + u) = _
          rw [hI₀, show ((0 : ℕ) : ℤ) + t - H + u = s + u by omega]
          exact ref u (by omega)
        have e1 : Bd.ent (-(T : ℤ) - u) ((0 : ℕ) : ℤ) = 0 := xneg _ _ (by omega)
        have open' : Bd.arm u I₀ * Bd.ent ((N : ℤ) - t) ((N : ℤ) - t + T + u)
            = Φ u ((y : ZMod g) + s)
              * Bd.ent ((N : ℤ) - (s + H)) ((N : ℤ) - (s + H - T - u)) := by
          rw [show (N : ℤ) - t = N - (s + H) by omega,
            show (N : ℤ) - (s + H) + T + u = N - (s + H - T - u) by ring]
          rcases Nat.lt_or_ge (I₀ + H) u with c | c
          · rw [jbig _ _ (by omega), mul_zero, mul_zero]
          rw [hBd, L.board_arms lzN u ug I₀ (by omega) (by omega) (Or.inl (by rwa [cI₀])), cI₀]
        have r2 : Bd.ent ((t : ℤ) - T - u) t = Bd.ent ((s : ℤ) + H - T - u) (s + H) := by
          rw [ht]
        unfold Board.arms
        change (Bd.arm u I₀ + Bd.arm u (N - t)) * Bd.ent (-(T : ℤ) - u) ((0 : ℕ) : ℤ)
          - (Bd.arm u (N - 0) + Bd.arm u (N - t))
            * Bd.ent (I₀ : ℤ) (((0 : ℕ) : ℤ) + t - Bd.e + u)
          + Bd.arm u (N - 0) * Bd.ent ((t : ℤ) - T - u) t
          - Bd.arm u I₀ * Bd.ent ((N : ℤ) - t) ((N : ℤ) - t + T + u) = _
        rw [e1, r1, r2, col, open', Nat.sub_zero]
        rcases eq_or_ne u H with uH | uH
        · have r3 : Bd.ent ((s : ℤ) + H - T - u) (s + H) = domC g N F₁ h.left (T + u) (s - T) := by
            rw [show (s : ℤ) + H - T - u = s - T by omega, show (s : ℤ) + H = s + u by omega]
            exact ref u (by omega)
          rw [r3]
          ring
        have close : Bd.arm u N = -Φ u ((u : ZMod g) - H) := by
          rcases lt_or_gt_of_ne uH with c | c
          · have z : Bd.arm u N = 0 := by
              change armF Bd.X N H u N = 0
              exact ite_eq_right (by omega)
            have := pad u c (u - H) le_rfl (by omega)
            rw [cuH] at this
            rw [z, this, neg_zero]
          have cj : ((u - H : ℕ) : ZMod g) = (u : ZMod g) - H := by
            rw [Nat.cast_sub c.le]
          rw [Bd.arm_skew (j := u - H) (by change N + (u - H) + H = N + u; omega), hBd,
            L.board_arms lzN u ug (u - H) (by omega) (by omega) (Or.inr uH), cj]
        rw [close]
        ring
      rw [refsum, sum_congr rfl term] at O
      rw [hderiv, hquad, O, add_left_inj, ← sub_eq_zero, ← sum_sub_distrib] at P
      refine Eq.trans ?_ (neg_eq_zero.2 P)
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun u _ => ?_
      ring
  rw [sum_add_distrib, sum_eq_zero same, add_zero] at key
  exact key

/-- `eq:transfer-contact` with a full strict margin. -/
theorem contact_domC [NeZero g] {h : Coequal F₁ G₁ N} (L : Lists h H g Φ) {d : ℕ}
    {B : ZMod d → HField} (C : Chain H d g B Φ)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) (hN : g ∣ N)
    {T : ℕ} (hT1 : 1 ≤ T) (hTg : T ≤ g) {y s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g)
    (iy : (g : ℤ) ≤ y ∧ y + T + g ≤ N) (start : (y : ZMod g) + s ≠ 0)
    (stop : (y : ZMod g) + T = 0)
    (exc : domC g N F₁ h.left (T + H) (y + s) = domC g N F₁ h.left (T + H) (s - T))
    (trans : ∀ u ≤ g - T, 0 < s + u → Φ u ((u : ZMod g) - H) + Φ u (s + u) ≠ 0 →
      domC g N F₁ h.left (T + u) (y + s) = domC g N F₁ h.left (T + u) (s - T)) :
    ∑ u ∈ range (g - T + 1),
      (Φ u ((y : ZMod g) + s) - Φ u (s + u)) * domC g N F₁ h.left (T + u) (y - u) = 0 := by
  have Hg := lt_of_lt_of_le C.lt
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne g)) C.dvd)
  exact contact_domC_at L C refl hN hT1 hTg s1 s2 (by omega) (by omega) start stop exc trans

end SkewExistenceAyb.Wide
