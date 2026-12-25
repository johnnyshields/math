/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Smallest
import SkewExistenceAyb.FullDiagonal.WindowWords

/-!
# `eq:transfer-difference` across two domains

`shields-2026-skew-existence-ayb.tex`, `subsec:full-domains` and `subsec:full-ordered`: each
placement is read in the smallest domain containing its two derivative positions.

* `Lists.board_arms`: in a domain the lists are the profiles at every input off the exceptional
  class.
* `Domain.placement`: `eq:ordered` at one placement, its linear part written in the entries
  `domEntry` of the whole word, apart from the two terms at the ends of the domain.
* `Domain.opening_strip`, `closing_strip`: the strips at the two ends are common to the domains.
* `Lists.quad`: the quadratic terms of a domain depend on the positions only through the
  profiles.
* `transfer_domains`: `eq:transfer-difference` for `domC`.
-/

namespace SkewExistenceAyb.FullDiagonal

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing

variable {g H N N₁ N₂ : ℕ} {F₁ G₁ F₂ G₂ : Diagram} {Φ : ℕ → ZMod g → HField}

theorem Lists.board_arms {h : Coequal F₁ G₁ N} (L : Lists h H g Φ) (hN : (N : ZMod g) = 0) :
    ∀ u < g, ∀ i : ℕ, u ≤ i + H → i ≤ N → ((i : ZMod g) ≠ 0 ∨ u ≠ H) →
      (h.board H L.reach).arm u i = Φ u i := by
  intro u hu i h1 h2 off
  change armF (SkewExistenceAyb.ent h.xM) N H u i = _
  by_cases c : H + i ≤ N + u
  · rw [armF, ite_eq_left (by omega)]
    exact L.arms u hu i h1 h2 (by omega) off
  have e : (i : ZMod g) = (((i : ℤ) - N : ℤ) : ZMod g) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hN, sub_zero]
  rw [armF, ite_eq_right (by omega), e]
  exact (L.blank u (by omega) _ (by omega) (by omega)).symm

/-- The list at the column of the derivative. -/
private theorem arm_column {h : Coequal F₁ G₁ N} (L : Lists h H g Φ) (hN : (N : ZMod g) = 0)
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

/-- **One placement in its domain** (`subsec:full-ordered`).  The differentiated value is the
quadratic terms, the two moving families read in the entries of the whole word, and the two
terms at the ends of the domain. -/
theorem Domain.placement [NeZero g] {h : Coequal F₁ G₁ N} {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') {d : ℕ} {B : ZMod d → HField} (C : Chain H d g B Φ)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) (hHg : H < g)
    {T : ℕ} (hT1 : 1 ≤ T) (hTg : T ≤ g) {y s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g)
    {I J t : ℕ} (hI : (I : ℤ) = y + s) (hJ : (J : ℤ) = y + T) (ht : (t : ℤ) = s + H)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l) (small : Smallest D g l I J)
    (Ig : (y : ZMod g) + s ≠ 0) (Jg : (y : ZMod g) + T ≠ 0) :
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
  have nJ : ¬g ∣ J := fun c => Jg (by rw [← cJ]; exact (ZMod.natCast_eq_zero_iff _ _).2 c)
  have two := S.two
  have O := Bd.ordered_arms (x := y) (T := T) (t := t) (I := I) (J := J) (U := l + g + H + 1)
    (by change (I : ℤ) = y + t - H; omega) hJ (by change I ≤ l; omega) (by change J ≤ l; omega)
    (by omega) (by change t ≤ l; omega) (by change H + l < l + g + H + 1; omega)
  change Bd.deriv I (l - J) (l - t)
    = ∑ u ∈ range (l + g + H + 1), Bd.arms y T t I J u + quadPart Bd.X I (l - J) (l - t) at O
  rw [O]
  congr 1
  -- the entries
  have colA := S.read_column C I0 J0 Jl Il small nJ (s := s) (T := T) hT1 (by omega) (by omega)
    (by omega)
  have rowB := S.read_row C I0 J0 Jl Il small nI nJ (s := s) (T := T) hT1 (by omega) (by omega)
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
      arm_column S.lists lz hHg refl s1 s2 ht (by omega) two hu
    -- the list at the closing
    have close : Bd.arm u (l - J) = -Φ u ((y : ZMod g) + T - H + u)
        ∨ Bd.arm u (l - J) = 0 ∧ (l : ℤ) < J + u - H := by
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
      have priv : (j : ZMod g) ≠ 0 ∨ u ≠ H := by
        by_cases hu' : u = H
        swap
        · exact Or.inr hu'
        refine Or.inl fun q => Jg ?_
        rwa [cj, hu', sub_add_cancel] at q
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
      rcases colA u with r | ⟨-, r⟩
      · rw [r]
      have yu : (y : ZMod g) = (u : ZMod g) := by
        have : (((y - u : ℤ)) : ZMod g) = 0 := r
        rw [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at this
        exact this
      rw [yu, add_comm (u : ZMod g), sub_self, zero_mul, zero_mul]
    have P2 : (Bd.arm u (l - J) + Bd.arm u (l - t)) * Bd.ent (y + s) (y + T + s + u)
        = -((Φ u ((y : ZMod g) + T - H + u) + Φ u (s + u))
          * shifted g h a (y + s) (y + T + s + u)) := by
      rcases close with e | ⟨-, c⟩
      swap
      · rw [zl _ _ (by omega), S.shifted_right (by omega) (by omega) (by omega), mul_zero,
          mul_zero, neg_zero]
      rw [e, col, ← neg_add, neg_mul]
      congr 1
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
    have P3 : Bd.arm u (l - J) * Bd.ent ((s : ℤ) + H - T - u) (s + H)
        = -(Φ u ((y : ZMod g) + T - H + u) * Bd.ent ((s : ℤ) + H - T - u) (s + H)) := by
      rcases close with e | ⟨-, c⟩
      · rw [e, neg_mul]
      rw [zx _ _ (by omega), mul_zero, mul_zero, neg_zero]
    have P4 : Bd.arm u I * Bd.ent ((l : ℤ) - (s + H)) ((l : ℤ) - (s + H) + T + u)
        = Φ u ((y : ZMod g) + s)
          * Bd.ent ((l : ℤ) - (s + H)) ((l : ℤ) - (s + H) + T + u) := by
      rcases open' with e | ⟨-, c⟩
      · rw [e]
      rw [zl _ _ (by omega), mul_zero, mul_zero]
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
    have a1 : Bd.ent (y - u) (y + T) = 0 := by
      rcases colA u with r | ⟨r, -⟩
      · rw [r, z3]
      omega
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

/-- A sum which lives on an interval of indices is read from an integer first index. -/
private theorem sum_shiftZ {p0 : ℤ} {n m : ℕ} {f : ℕ → HField}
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
theorem Lists.quad {h : Coequal F₁ G₁ N} (L : Lists h H g Φ) (hN : (N : ZMod g) = 0)
    (two : 2 * g ≤ N) (hHg : H < g)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) {T : ℕ} (hT1 : 1 ≤ T)
    (hTH : T ≤ H) {y s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g) {I J t : ℕ}
    (hI : (I : ℤ) = y + s) (hJ : (J : ℤ) = y + T) (ht : (t : ℤ) = s + H) (I0 : 0 < I)
    (IN : I < N) (J0 : 0 < J) (JN : J < N) :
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
    have a := arm_column L hN hHg refl s1 s2 ht (by omega) two vg
    rw [← hBd, Bd.arm_skew (j := i) (by change N - t + i + H = N + v; omega), neg_inj] at a
    rw [← a]
    change _ = armF Bd.X N H v i
    rw [armF, ite_eq_left (by omega), show N + v - H - i = N - t by omega]
  have cy : ∀ u : ℕ, (((y - u : ℤ)) : ZMod g) = (y : ZMod g) - u := fun u => by
    rw [Int.cast_sub, Int.cast_natCast]
  unfold quadPart
  congr 1
  congr 1
  · rw [sum_shiftZ (p0 := (N : ℤ) - H - I) (m := H - T + 1)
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
  · rw [sum_shiftZ (p0 := (N : ℤ) - H - I) (m := H - T + 1)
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
  · rw [sum_shiftZ (p0 := (J : ℤ) - H) (m := H - T + 1)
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

/-- **The strip at the openings** is common to the domains. -/
theorem Domain.opening_strip [NeZero g] {h : Coequal F₁ G₁ N} {a l d : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') (L : Lists h H g Φ) {B : ZMod d → HField} (C : Chain H d g B Φ)
    (hN : g ∣ N) {x j : ℤ} (xj : x < j) (jg : j < g) :
    (S.pair.board H S.lists.reach).ent x j = (h.board H L.reach).ent x j := by
  have fit := S.fit
  have two := S.two
  rcases lt_or_ge x 0 with x0 | x0
  · change cint _ x _ = cint _ x _
    rw [cint, cint, ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le x0
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ j by omega)
  change cint (SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left)) p ((l : ℤ) - q)
    = cint (SkewExistenceAyb.ent (cM h.left h.span_left)) p ((N : ℤ) - q)
  rw [cint, cint, ite_eq_left (by omega), ite_eq_left (by omega),
    show ((l : ℤ) - q).toNat = l - q by omega, show ((N : ℤ) - q).toNat = N - q by omega,
    Int.toNat_natCast]
  refine cM_strip h.left S.pair.left h.span_left S.pair.span_left (by omega) (by omega)
    (fun t ht => ?_) (fun t ht => ?_) (L.alignedItems C hN) (by omega) (by omega)
  · have := S.units t ht
    rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
  · have := S.turned t ht
    rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this

/-- **The strip at the closings** is common to the domains. -/
theorem Domain.closing_strip [NeZero g] {h : Coequal F₁ G₁ N} {a l d : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') (L : Lists h H g Φ) {B : ZMod d → HField} (C : Chain H d g B Φ)
    (hN : g ∣ N) {p k : ℤ} (kp : k < p) (pg : p < g) :
    (S.pair.board H S.lists.reach).ent ((l : ℤ) - p) ((l : ℤ) - k)
      = (h.board H L.reach).ent ((N : ℤ) - p) ((N : ℤ) - k) := by
  have fit := S.fit
  have two := S.two
  have gN : g ≤ N := by omega
  rcases lt_or_ge k 0 with k0 | k0
  · change cint _ _ ((l : ℤ) - (l - k)) = cint _ _ ((N : ℤ) - (N - k))
    rw [cint, cint, ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le k0
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ p by omega)
  rw [← ent_board_rot (h := S.pair) (hreach := S.lists.reach),
    ← ent_board_rot (h := h) (hreach := L.reach)]
  change cint (SkewExistenceAyb.ent (cM S.pair.rot.left S.pair.rot.span_left)) q ((l : ℤ) - r)
    = cint (SkewExistenceAyb.ent (cM h.rot.left h.rot.span_left)) q ((N : ℤ) - r)
  rw [cint, cint, ite_eq_left (by omega), ite_eq_left (by omega),
    show ((l : ℤ) - r).toNat = l - r by omega, show ((N : ℤ) - r).toNat = N - r by omega,
    Int.toNat_natCast]
  refine cM_strip h.rot.left S.pair.rot.left h.rot.span_left S.pair.rot.span_left (by omega)
    (by omega) (fun t ht => ?_) (fun t ht => ?_)
    ((L.alignedItems C hN).rotate h.left (by rw [h.span_left]; exact hN)) (by omega) (by omega)
  · have := S.turned t ht
    rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
  · have := S.units t ht
    rw [← rotate_rotate_uS S.pair.left, ← rotate_rotate_uS h.left] at this
    rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this

/-- **`eq:transfer-difference` for the entries in the smallest domain** (`subsec:full-ordered`):
two placements away from the ends of the word, a closing position off `g`. -/
theorem transfer_domains_at [NeZero g] {h : Coequal F₁ G₁ N} (L : Lists h H g Φ) {d : ℕ}
    {B : ZMod d → HField} (C : Chain H d g B Φ)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) (hN : g ∣ N)
    {T : ℕ} (hT1 : 1 ≤ T) (hTg : T ≤ g)
    {y₁ y₂ s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g)
    (iy₁ : 0 < y₁ + s ∧ y₁ + s < N ∧ 0 < y₁ + T ∧ y₁ + T < N)
    (iy₂ : 0 < y₂ + s ∧ y₂ + s < N ∧ 0 < y₂ + T ∧ y₂ + T < N)
    (two : 2 * g ≤ N) (e : (y₁ : ZMod g) = (y₂ : ZMod g)) (start : (y₁ : ZMod g) + s ≠ 0)
    (stop : (y₁ : ZMod g) + T ≠ 0) :
    ∑ u ∈ range (g - T + 1),
        (Φ u ((y₁ : ZMod g) + s) - Φ u (s + u))
          * (domC g N F₁ h.left (T + u) (y₁ - u) - domC g N F₁ h.left (T + u) (y₂ - u))
      + ∑ u ∈ range (g - T + 1),
        (Φ u ((y₁ : ZMod g) + T - H + u) + Φ u (s + u))
          * (domC g N F₁ h.left (T + u) (y₁ + s) - domC g N F₁ h.left (T + u) (y₂ + s)) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg : H < g := lt_of_lt_of_le C.lt (Nat.le_of_dvd g0 C.dvd)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = s + H := ⟨(s + H).toNat, by omega⟩
  -- each placement in its domain
  have place : ∀ y : ℤ, (0 < y + s ∧ y + s < N ∧ 0 < y + T ∧ y + T < N) →
      (y : ZMod g) = (y₁ : ZMod g) →
      ∃ (a l : ℕ) (D D' : Diagram) (S : Domain h H g Φ a l D D') (I J : ℕ),
        (I : ZMod g) = (y₁ : ZMod g) + s - a ∧ (J : ZMod g) = (y₁ : ZMod g) + T - a ∧
        (a : ZMod g) = 0 ∧ 0 < J ∧ I < l ∧ J < l ∧
        (a : ℤ) + I = y + s ∧ (a : ℤ) + J = y + T ∧ Smallest D g l I J := by
    intro y iy ey
    obtain ⟨I, hI⟩ : ∃ I : ℕ, (I : ℤ) = y + s := ⟨(y + s).toNat, by omega⟩
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℤ) = y + T := ⟨(y + T).toNat, by omega⟩
    obtain ⟨a, l, D, D', S, ⟨i1, i2⟩, ⟨j1, j2⟩, small⟩ :=
      exists_domain (I := I) (J := J) L C hN two (by omega) (by omega) (by omega) (by omega)
    have az : (a : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_offset
    refine ⟨a, l, D, D', S, I - a, J - a, ?_, ?_, az, by omega, by omega, by omega, by omega,
      by omega, small⟩
    · rw [Nat.cast_sub i1.le, ← Int.cast_natCast (R := ZMod g) I, hI, Int.cast_add, ey]
    · rw [Nat.cast_sub j1.le, ← Int.cast_natCast (R := ZMod g) J, hJ, Int.cast_add,
        Int.cast_natCast, ey]
  -- the identity at a placement, in the coordinates of the word
  have one : ∀ y : ℤ, (0 < y + s ∧ y + s < N ∧ 0 < y + T ∧ y + T < N) →
      (y : ZMod g) = (y₁ : ZMod g) →
      ∃ (a l : ℕ) (D D' : Diagram) (S : Domain h H g Φ a l D D') (I J : ℕ),
        (I : ZMod g) = (y₁ : ZMod g) + s - a ∧ (J : ZMod g) = (y₁ : ZMod g) + T - a ∧
        (a : ZMod g) = 0 ∧ 0 < J ∧ (a : ℤ) + I = y + s ∧ (a : ℤ) + J = y + T ∧ I < l ∧ J < l ∧
        0 < I ∧
        (S.pair.board H S.lists.reach).deriv I (l - J) (l - t)
          = (∑ u ∈ range (g - T + 1),
              ((Φ u ((y₁ : ZMod g) + s) - Φ u (s + u)) * domC g N F₁ h.left (T + u) (y - u)
                + (Φ u ((y₁ : ZMod g) + T - H + u) + Φ u (s + u))
                  * domC g N F₁ h.left (T + u) (y + s)
                - Φ u ((y₁ : ZMod g) + T - H + u)
                  * (h.board H L.reach).ent ((s : ℤ) + H - T - u) (s + H)
                - Φ u ((y₁ : ZMod g) + s)
                  * (h.board H L.reach).ent ((N : ℤ) - (s + H))
                      ((N : ℤ) - (s + H - T - u))))
            + quadPart (S.pair.board H S.lists.reach).X I (l - J) (l - t) := by
    intro y iy ey
    obtain ⟨a, l, D, D', S, I, J, cI, cJ, az, J0, Il, Jl, gI, gJ, small⟩ := place y iy ey
    have I0 : 0 < I := by
      refine Nat.pos_of_ne_zero fun c => start ?_
      rw [c, Nat.cast_zero, az, sub_zero] at cI
      exact cI.symm
    refine ⟨a, l, D, D', S, I, J, cI, cJ, az, J0, gI, gJ, Il, Jl, I0, ?_⟩
    have ya : (((y - a : ℤ)) : ZMod g) = (y₁ : ZMod g) := by
      rw [Int.cast_sub, Int.cast_natCast, az, sub_zero, ey]
    have P := S.placement C refl Hg hT1 hTg (y := y - a) s1 s2 (I := I) (J := J) (t := t)
      (by omega) (by omega) ht I0 Il J0 Jl small (by rwa [ya]) (by rwa [ya])
    rw [ya] at P
    rw [P]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    have c1 : shifted g h a (y - a - u) (y - a + T) = domC g N F₁ h.left (T + u) (y - u) := by
      unfold shifted domC
      rw [show (a : ℤ) + (y - a - u) = y - u by ring,
        show (a : ℤ) + (y - a + T) = y - u + (T + u : ℕ) by push_cast; ring]
      split_ifs with c
      · congr 1
        omega
      · rfl
    have c2 : shifted g h a (y - a + s) (y - a + T + s + u)
        = domC g N F₁ h.left (T + u) (y + s) := by
      unfold shifted domC
      rw [show (a : ℤ) + (y - a + s) = y + s by ring,
        show (a : ℤ) + (y - a + T + s + u) = y + s + (T + u : ℕ) by push_cast; ring]
      split_ifs with c
      · congr 1
        omega
      · rfl
    have c3 := S.opening_strip L C hN (x := (s : ℤ) + H - T - u) (j := s + H) (by omega) s2
    have c4 := S.closing_strip L C hN (p := (s : ℤ) + H) (k := s + H - T - u) (by omega) s2
    rw [show (l : ℤ) - (s + H - T - u) = (l : ℤ) - (s + H) + T + u by ring] at c4
    rw [c1, c2, c3, c4]
  obtain ⟨a₁, l₁, D₁, D₁', S₁, I₁, J₁, cI₁, cJ₁, az₁, J01, gI₁, gJ₁, Il₁, Jl₁, I01, E₁⟩ :=
    one y₁ iy₁ rfl
  obtain ⟨a₂, l₂, D₂, D₂', S₂, I₂, J₂, cI₂, cJ₂, az₂, J02, gI₂, gJ₂, Il₂, Jl₂, I02, E₂⟩ :=
    one y₂ iy₂ e.symm
  have eI : (I₁ : ZMod g) = I₂ := by rw [cI₁, cI₂, az₁, az₂]
  have eJ : (J₁ : ZMod g) = J₂ := by rw [cJ₁, cJ₂, az₁, az₂]
  have hquad : quadPart (S₁.pair.board H S₁.lists.reach).X I₁ (l₁ - J₁) (l₁ - t)
      = quadPart (S₂.pair.board H S₂.lists.reach).X I₂ (l₂ - J₂) (l₂ - t) := by
    rcases le_or_gt T H with c | c
    · have lz : ∀ {l : ℕ}, g ∣ l → (l : ZMod g) = 0 := fun d =>
        (ZMod.natCast_eq_zero_iff _ _).2 d
      have q : ∀ (a l : ℕ) (D D' : Diagram) (S : Domain h H g Φ a l D D') (I J : ℕ) (y : ℤ),
          (a : ℤ) + I = y + s → (a : ℤ) + J = y + T → 0 < I → I < l → 0 < J → J < l →
          (a : ZMod g) = 0 → (y : ZMod g) = (y₁ : ZMod g) →
          quadPart (S.pair.board H S.lists.reach).X I (l - J) (l - t)
            = ∑ u ∈ range (H - T + 1),
                Φ u ((y₁ : ZMod g) + s) * Φ (H - T - u) ((y₁ : ZMod g) - u)
              + ∑ u ∈ range (H - T + 1), (if (u : ℤ) ≤ H + s - T then
                  Φ u ((y₁ : ZMod g) + s) * Φ (H - T - u) ((s : ZMod g) + (H - T - u : ℕ))
                else 0)
              - ∑ u ∈ range (H - T + 1), (if (u : ℤ) ≤ H + s - T then
                  Φ (H - T - u) ((s : ZMod g) + (H - T - u : ℕ))
                    * Φ u ((y₁ : ZMod g) + T - H + u) else 0) := by
        intro a l D D' S I J y h1 h2 I0 Il J0 Jl az ey
        have e : (((y - a : ℤ)) : ZMod g) = (y₁ : ZMod g) := by
          rw [Int.cast_sub, Int.cast_natCast, az, sub_zero, ey]
        rw [S.lists.quad (lz S.dvd_span) S.two Hg refl hT1 c (y := y - a) s1 s2 (by omega)
          (by omega) ht I0 Il J0 Jl, e]
      rw [q _ _ _ _ S₁ I₁ J₁ y₁ gI₁ gJ₁ I01 Il₁ J01 Jl₁ az₁ rfl,
        q _ _ _ _ S₂ I₂ J₂ y₂ gI₂ gJ₂ I02 Il₂ J02 Jl₂ az₂ e.symm]
    have z : ∀ (a l : ℕ) (D D' : Diagram) (S : Domain h H g Φ a l D D') (I J : ℕ) (y : ℤ),
        (a : ℤ) + I = y + s → (a : ℤ) + J = y + T → I < l → J < l →
        quadPart (S.pair.board H S.lists.reach).X I (l - J) (l - t) = 0 := by
      intro a l D D' S I J y h1 h2 h3 h4
      have := S.two
      refine (S.pair.board H S.lists.reach).quadPart_eq_zero ?_
      change I + (l - J) + (l - t) + 2 * H < 2 * l
      omega
    exact (z _ _ _ _ S₁ I₁ J₁ y₁ gI₁ gJ₁ Il₁ Jl₁).trans
      (z _ _ _ _ S₂ I₂ J₂ y₂ gI₂ gJ₂ Il₂ Jl₂).symm
  -- the two differentiated values agree
  have hderiv : (S₁.pair.board H S₁.lists.reach).deriv I₁ (l₁ - J₁) (l₁ - t)
      = (S₂.pair.board H S₂.lists.reach).deriv I₂ (l₂ - J₂) (l₂ - t) := by
    have two₁ := S₁.two
    have two₂ := S₂.two
    -- the value is zero below the reach, and a profile otherwise
    have val : ∀ (a l : ℕ) (D D' : Diagram) (S : Domain h H g Φ a l D D') (I J : ℕ) (y : ℤ),
        (a : ℤ) + I = y + s → (a : ℤ) + J = y + T → I < l → J < l →
        (I : ZMod g) = (y₁ : ZMod g) + s - a → (a : ZMod g) = 0 → T ≤ t →
        SkewExistenceAyb.ent S.pair.xM I (l - J) = Φ (t - T) ((y₁ : ZMod g) + s) := by
      intro a l D D' S I J y h1 h2 h3 h4 cI az tT
      have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
      have c : (I : ZMod g) = (y₁ : ZMod g) + s := by rw [cI, az, sub_zero]
      have arm : (S.pair.board H S.lists.reach).arm (t - T) I
          = SkewExistenceAyb.ent S.pair.xM I (l - J) := by
        change armF (SkewExistenceAyb.ent S.pair.xM) l H (t - T) I = _
        rw [armF, ite_eq_left (by omega), show l + (t - T) - H - I = l - J by omega]
      rw [← arm, S.lists.board_arms lz (t - T) (by omega) I (by omega) (by omega)
        (Or.inl (by rwa [c])), c]
    have zero : ∀ (a l : ℕ) (D D' : Diagram) (S : Domain h H g Φ a l D D') (I J : ℕ) (y : ℤ),
        (a : ℤ) + I = y + s → (a : ℤ) + J = y + T → J < l → t < T →
        SkewExistenceAyb.ent S.pair.xM I (l - J) = 0 := by
      intro a l D D' S I J y h1 h2 h3 h4
      exact S.lists.reach _ _ (by omega)
    refine deriv_eq_deriv S₁.pair S₂.pair S₁.lists.reach S₂.lists.reach (L := g + (t - T) + 1)
      (by omega) (by omega) (by omega) (by omega) ?_ (fun n hn => ?_) (fun m hm => ?_)
    · rcases Nat.lt_or_ge t T with c | c
      · rw [zero _ _ _ _ S₁ I₁ J₁ y₁ gI₁ gJ₁ Jl₁ c, zero _ _ _ _ S₂ I₂ J₂ y₂ gI₂ gJ₂ Jl₂ c]
      rw [val _ _ _ _ S₁ I₁ J₁ y₁ gI₁ gJ₁ Il₁ Jl₁ cI₁ az₁ c,
        val _ _ _ _ S₂ I₂ J₂ y₂ gI₂ gJ₂ Il₂ Jl₂ cI₂ az₂ c]
    · rcases Nat.lt_or_ge t T with c | c
      · rw [zero _ _ _ _ S₁ I₁ J₁ y₁ gI₁ gJ₁ Jl₁ c]
        exact map_zero (dhHom _)
      rw [val _ _ _ _ S₁ I₁ J₁ y₁ gI₁ gJ₁ Il₁ Jl₁ cI₁ az₁ c]
      exact L.letters C hN two (by omega) _ (Or.inl start) _ (by
        change g + (t - T) < (n.toPNat' : ℕ)
        rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
        omega)
    · rw [S₁.weights m (by omega), S₂.weights m (by omega)]
  have key := hderiv
  rw [E₁, E₂, hquad, add_left_inj, ← sub_eq_zero, ← sum_sub_distrib] at key
  rw [← sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun u _ => ?_) key
  ring

/-- `eq:transfer-difference` with a full strict margin at either placement. -/
theorem transfer_domains [NeZero g] {h : Coequal F₁ G₁ N} (L : Lists h H g Φ) {d : ℕ}
    {B : ZMod d → HField} (C : Chain H d g B Φ)
    (refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) (hN : g ∣ N)
    {T : ℕ} (hT1 : 1 ≤ T) (hTg : T ≤ g)
    {y₁ y₂ s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g)
    (iy₁ : (g : ℤ) ≤ y₁ ∧ y₁ + T + g ≤ N) (iy₂ : (g : ℤ) ≤ y₂ ∧ y₂ + T + g ≤ N)
    (e : (y₁ : ZMod g) = (y₂ : ZMod g)) (start : (y₁ : ZMod g) + s ≠ 0)
    (stop : (y₁ : ZMod g) + T ≠ 0) :
    ∑ u ∈ range (g - T + 1),
        (Φ u ((y₁ : ZMod g) + s) - Φ u (s + u))
          * (domC g N F₁ h.left (T + u) (y₁ - u) - domC g N F₁ h.left (T + u) (y₂ - u))
      + ∑ u ∈ range (g - T + 1),
        (Φ u ((y₁ : ZMod g) + T - H + u) + Φ u (s + u))
          * (domC g N F₁ h.left (T + u) (y₁ + s) - domC g N F₁ h.left (T + u) (y₂ + s)) = 0 := by
  have Hg := lt_of_lt_of_le C.lt
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne g)) C.dvd)
  exact transfer_domains_at L C refl hN hT1 hTg s1 s2 (by omega) (by omega) (by omega) e start stop

end SkewExistenceAyb.FullDiagonal
