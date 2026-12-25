/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Tower
import SkewExistenceAyb.CutDomains.Idempotence

/-!
# `eq:cut-difference` for placements in any two domains, and for the smallest-domain entries

On the lower comparison of `lem:two-cuts`, from the translation of the smallest-domain entries at
the reaches in `(T, b)` and the two cuts of the word:

* `joint_entries`: at `h = c` and grade `b - c` the two moving entries are one number.
* `sub_first`: the first identity for placements in any two domains; `item_word_descent` is the
  case of a wide item and the word.
* `sub_second`: the second identity, `(B x + B (x + T)) D x = 0`, from compensated idempotence,
  diagonal entries included.
* `cut_first`, `cut_second`: both identities for the differences of the word's smallest-domain
  entries at every private start, `T > 0`.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' E E' : Diagram} {N a a₁ a₂ l l₁ l₂ b c A C s x y x₁ x₂ y₁ y₂ h₀ T : ℕ}
  {B : ZMod b → HField} {h : Coequal F G N}
  {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k₁ : Coequal D D' l₁} {kr₁ : ∀ i j, i + j + 0 < l₁ → SkewExistenceAyb.ent k₁.xM i j = 0}
  {k₂ : Coequal E E' l₂} {kr₂ : ∀ i j, i + j + 0 < l₂ → SkewExistenceAyb.ent k₂.xM i j = 0}

/-- A domain as a placed domain. -/
theorem Sub.placed {k : Coequal D D' l}
    {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
    (S : Sub h hreach b c B k kr a) : Placed h hreach b c B (k.board 0 kr) a :=
  { facts := S.facts, offset := S.offset, fit := S.fit, arms := S.arms }

/-- The entry of a board of a comparison at natural positions. -/
theorem board_nat {k : Coequal D D' l}
    {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0} {p q : ℕ} (ql : q ≤ l) :
    (k.board 0 kr).ent p q = SkewExistenceAyb.ent (cM k.left k.span_left) p (l - q) := by
  change cint (SkewExistenceAyb.ent (cM k.left k.span_left)) p ((l : ℤ) - q) = _
  rw [cint, ite_eq_left (by omega), show ((p : ℤ)).toNat = p by omega,
    show ((l : ℤ) - q).toNat = l - q by omega]

private theorem near_grid {x c b T r : ℕ} (hr : r = T + (b - c)) (cb : c < b) (q : x < b - c) :
    0 < b - (x + c) ∧ b - (x + c) ≤ r ∧ x + c + (b - (x + c)) = b := by omega

private theorem near_closing {x c b T l r : ℕ} (hr : r = T + (b - c)) (cb : c < b)
    (fit : x + c + T < l) (q : l < x + T + b) :
    l - (x + c) < r ∧ x + c + (l - (x + c)) = l := by omega

/-- **At `h = c` and grade `u = b - c` the two moving entries of a placement are one number,
the same in every domain**: the second interval is the first translated by `b`, both endpoints are
private, and the reach `T + b - c` lies in `(T, b)`. -/
theorem joint_entries (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (S₁ : Sub h hreach b c B k₁ kr₁ a₁)
    (S₂ : Sub h hreach b c B k₂ kr₂ a₂) (H : Translates h b c T) (bA : b ≤ A) (AN : A ≤ N - b)
    (bdA : b ∣ A) (cutA : heightB F (A - 1) = 1) (bC : b ≤ C) (CN : C ≤ N - b)
    (bdC : b ∣ N - C) (cutC : heightB F C = 1) (e : (x₁ : ZMod b) = x₂) (c0 : 0 < c)
    (Tc : T < c) (x2 : (x₁ : ZMod b) + T ≠ c) (land : (x₁ : ZMod b) + c ≠ 0)
    (fit₁ : x₁ + c + T < l₁) (fit₂ : x₂ + c + T < l₂)
    (outer₁ : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l₁ →
      b + c < l' → ¬(a' < x₁ ∧ x₁ + c + T < a' + l'))
    (outer₂ : ∀ a' l', IsPositiveItem (wordX E) (wordY E) a' (a' + l') → a' + l' < l₂ →
      b + c < l' → ¬(a' < x₂ ∧ x₂ + c + T < a' + l')) :
    ∃ V : HField,
      ((k₁.board 0 kr₁).ent ((x₁ : ℤ) - (b - c : ℕ)) (x₁ + T : ℕ) = V ∧
        (k₁.board 0 kr₁).ent (x₁ + c : ℕ) (x₁ + T + c + (b - c) : ℕ) = V) ∧
      ((k₂.board 0 kr₂).ent ((x₂ : ℤ) - (b - c : ℕ)) (x₂ + T : ℕ) = V ∧
        (k₂.board 0 kr₂).ent (x₂ + c : ℕ) (x₂ + T + c + (b - c) : ℕ) = V) ∧
      (V ≠ 0 → (b - c ≤ x₁ ∧ x₁ + T + b ≤ l₁) ∧ b - c ≤ x₂ ∧ x₂ + T + b ≤ l₂) := by
  classical
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have Nc : (N : ZMod b) = c := L.span
  -- the class of the second moving interval, and its obstructions
  obtain ⟨r, hr⟩ : ∃ r, r = T + (b - c) := ⟨_, rfl⟩
  have rb : r < b := by omega
  have Tr : T < r := by omega
  obtain ⟨y, hy⟩ : ∃ y : ZMod b, y = (x₁ : ZMod b) + c := ⟨_, rfl⟩
  have end_ : y + (r : ZMod b) = x₁ + T := by
    rw [hy, hr, Nat.cast_add, Nat.cast_sub cb.le, self]
    ring
  have end1 : y + (r : ZMod b) ≠ c := by rwa [end_]
  have y0 : y ≠ 0 := by rwa [hy]
  obtain ⟨Z, zg, zc, ze⟩ : ∃ Z : Prop, (∀ d, 0 < d → d ≤ r → y + (d : ZMod b) = 0 → Z) ∧
      (∀ d, d < r → y + (d : ZMod b) = c → Z) ∧
      (Z → ∃ d, (0 < d ∧ d ≤ r ∧ y + (d : ZMod b) = 0) ∨ (d < r ∧ y + (d : ZMod b) = c)) :=
    ⟨∃ d, (0 < d ∧ d ≤ r ∧ y + (d : ZMod b) = 0) ∨ (d < r ∧ y + (d : ZMod b) = c),
      fun d p q s => ⟨d, Or.inl ⟨p, q, s⟩⟩, fun d p q => ⟨d, Or.inr ⟨p, q⟩⟩, id⟩
  have zero : ∀ p : ℕ, (p : ZMod b) = y → p + r < N → Z →
      domEntry (b + c) F h.left p (p + r) = 0 := by
    intro p ep fit z
    have p1 : (p : ZMod b) ≠ 0 := by rw [ep]; exact y0
    have p2 : (p : ZMod b) + r ≠ c := by rw [ep]; exact end1
    obtain ⟨d, ⟨d0, dr, dz⟩ | ⟨dr, dz⟩⟩ := ze z
    · refine dom_zero_opening H Tr rb p1 p2 fit bA AN bdA cutA (z := p + d) (by omega)
        (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
      rw [Nat.cast_add, ep, dz]
    · refine dom_zero_closing L H Tr rb p1 p2 fit bC CN bdC cutC (z := p + d) (by omega)
        (by omega) ?_
      rw [Nat.cast_add, ep, dz]
  -- the common value, read at the first placement
  obtain ⟨V, hV⟩ : ∃ V : HField,
      V = if Z then 0 else domEntry (b + c) F h.left (x₁ + c) (x₁ + c + r) := ⟨_, rfl⟩
  have one : ∀ {X X' : Diagram} {l o x : ℕ} {k : Coequal X X' l}
      {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0},
      Sub h hreach b c B k kr o → (x : ZMod b) = x₁ → x + c + T < l →
      (∀ a' l', IsPositiveItem (wordX X) (wordY X) a' (a' + l') → a' + l' < l → b + c < l' →
        ¬(a' < x ∧ x + c + T < a' + l')) →
      ((k.board 0 kr).ent ((x : ℤ) - (b - c : ℕ)) (x + T : ℕ) = V ∧
        (k.board 0 kr).ent (x + c : ℕ) (x + T + c + (b - c) : ℕ) = V) ∧
      (¬Z → b - c ≤ x ∧ x + T + b ≤ l) := by
    intro X X' l o x k kr S ex fit outer
    have N' := S.two
    have Fk := S.fit
    have lc : (l : ZMod b) = c := S.facts.span
    have oz := (ZMod.natCast_eq_zero_iff _ _).2 S.offset
    have canon := moving_entries (h := k) (hreach := kr) (x := x) (h₀ := c) (T := T) S.facts cb
      (by omega) least cb.le outer
    have x2' : (x : ZMod b) + T ≠ c := by rwa [ex]
    have land' : (x : ZMod b) + c ≠ 0 := by rwa [ex]
    have xc : ((x + c : ℕ) : ZMod b) = y := by rw [Nat.cast_add, ex, hy]
    -- the distance of `x + c` to the grid and to the closing
    have low : x < b - c → Z := fun q => by
      obtain ⟨q1, q2, q3⟩ := near_grid hr cb q
      refine zg (b - (x + c)) q1 q2 ?_
      rw [← xc, ← Nat.cast_add, q3, self]
    have high : l < x + T + b → Z := fun q => by
      obtain ⟨q1, q2⟩ := near_closing hr cb fit q
      refine zc (l - (x + c)) q1 ?_
      rw [← xc, ← Nat.cast_add, q2, lc]
    have value : ∀ p : ℕ, (p : ZMod b) = y → p + r < N → (¬Z → x₁ + c + r < N) →
        domEntry (b + c) F h.left p (p + r) = V := by
      intro p ep fitp fit1
      by_cases z : Z
      · rw [hV, zero p ep fitp z, ite_eq_left z]
      rw [hV, ite_eq_right z]
      exact dom_translate H Tr rb (by rw [ep, hy, Nat.cast_add]) (by rw [ep]; exact y0)
        (by rw [ep]; exact end1) fitp (fit1 z)
    have fit1 : ¬Z → x₁ + c + r < N := by
      intro z
      have F1 := S₁.fit
      have lc1 : (l₁ : ZMod b) = c := S₁.facts.span
      have : x₁ + T + b ≤ l₁ := by
        by_contra q
        refine z (zc (l₁ - (x₁ + c)) (by omega) ?_)
        rw [hy, ← Nat.cast_add, ← Nat.cast_add,
          show x₁ + c + (l₁ - (x₁ + c)) = l₁ by omega, lc1]
      refine lt_of_le_of_ne (by omega) fun q => end1 ?_
      have : ((x₁ + c + r : ℕ) : ZMod b) = c := by rw [q, Nc]
      rw [Nat.cast_add, Nat.cast_add, ← hy] at this
      exact this
    have inN : ∀ p : ℕ, (p : ZMod b) = y → p + r ≤ N → p + r < N := by
      intro p ep le
      refine lt_of_le_of_ne le fun q => end1 ?_
      have : ((p + r : ℕ) : ZMod b) = c := by rw [q, Nc]
      rwa [Nat.cast_add, ep] at this
    refine ⟨⟨?_, ?_⟩, fun z => ⟨?_, ?_⟩⟩
    · rcases lt_or_ge x (b - c) with q | q
      · rw [ent_neg (by omega)]
        rw [hV, ite_eq_left (low q)]
      have start : ((x - (b - c) : ℕ) : ZMod b) = y := by
        rw [Nat.cast_sub q, Nat.cast_sub cb.le, self, ex, hy]
        ring
      have p1 : ((x - (b - c) : ℕ) : ZMod b) ≠ 0 := by rw [start]; exact y0
      rw [show (x : ℤ) - (b - c : ℕ) = ((x - (b - c) : ℕ) : ℤ) by omega, board_nat (by omega),
        canon.1 (x - (b - c)) (by omega) (by omega) p1 x2', S.entries _ _ (by omega) (by omega),
        show o + (x + T) = o + (x - (b - c)) + r by omega]
      have ep : ((o + (x - (b - c)) : ℕ) : ZMod b) = y := by rw [Nat.cast_add, oz, zero_add, start]
      exact value _ ep (inN _ ep (by omega)) fit1
    · rcases lt_or_ge l (x + T + b) with q | q
      · rw [show x + T + c + (b - c) = x + T + b by omega,
          ent_past (by change (l : ℤ) < ((x + T + b : ℕ) : ℤ); exact_mod_cast q)]
        rw [hV, ite_eq_left (high q)]
      have j1 : ((x + T + c + (b - c) : ℕ) : ZMod b) ≠ c := by
        rw [show x + T + c + (b - c) = x + T + b by omega, Nat.cast_add, Nat.cast_add, self,
          add_zero]
        exact x2'
      rw [board_nat (by omega), canon.2 (x + T + c + (b - c)) (by omega) (by omega) land' j1,
        S.entries _ _ (by omega) (by omega),
        show o + (x + T + c + (b - c)) = o + (x + c) + r by omega]
      have ep : ((o + (x + c) : ℕ) : ZMod b) = y := by rw [Nat.cast_add, oz, zero_add, xc]
      exact value _ ep (inN _ ep (by omega)) fit1
    · by_contra q
      exact z (low (by omega))
    · by_contra q
      exact z (high (by omega))
  obtain ⟨v1, p1⟩ := one S₁ rfl fit₁ outer₁
  obtain ⟨v2, p2⟩ := one S₂ e.symm fit₂ outer₂
  refine ⟨V, v1, v2, fun nz => ?_⟩
  have z : ¬Z := fun z => nz (by rw [hV, ite_eq_left z])
  exact ⟨p1 z, p2 z⟩

/-- **`eq:cut-difference`, first identity, for placements in any two domains.** -/
theorem sub_first (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (S₁ : Sub h hreach b c B k₁ kr₁ a₁)
    (S₂ : Sub h hreach b c B k₂ kr₂ a₂) (H : Translates h b c T) (bA : b ≤ A) (AN : A ≤ N - b)
    (bdA : b ∣ A) (cutA : heightB F (A - 1) = 1) (bC : b ≤ C) (CN : C ≤ N - b)
    (bdC : b ∣ N - C) (cutC : heightB F C = 1)
    (e : (x₁ : ZMod b) = x₂) (Tb : T < b) (x0 : 0 < x₁) (y0 : 0 < x₂)
    (x1 : (x₁ : ZMod b) ≠ 0) (x2 : (x₁ : ZMod b) + T ≠ c) (h0 : 0 < h₀)
    (hb : h₀ < b ∨ h₀ = b ∧ 0 < T ∧ 0 < c) (fit₁ : x₁ + h₀ + T < l₁) (fit₂ : x₂ + h₀ + T < l₂)
    (land : (x₁ : ZMod b) + h₀ ≠ 0)
    (diagonal : 0 < T ∨ (k₁.board 0 kr₁).ent h₀ h₀ = (k₂.board 0 kr₂).ent h₀ h₀ ∧
      (k₁.board 0 kr₁).ent ((l₁ : ℤ) - h₀) ((l₁ : ℤ) - h₀)
        = (k₂.board 0 kr₂).ent ((l₂ : ℤ) - h₀) ((l₂ : ℤ) - h₀))
    (outer₁ : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l₁ →
      b + c < l' → ¬(a' < x₁ ∧ x₁ + h₀ + T < a' + l'))
    (outer₂ : ∀ a' l', IsPositiveItem (wordX E) (wordY E) a' (a' + l') → a' + l' < l₂ →
      b + c < l' → ¬(a' < x₂ ∧ x₂ + h₀ + T < a' + l')) :
    (B ((x₁ : ZMod b) + h₀) - B h₀)
        * ((k₁.board 0 kr₁).ent x₁ (x₁ + T : ℕ) - (k₂.board 0 kr₂).ent x₂ (x₂ + T : ℕ))
      + (B ((x₁ : ZMod b) + T) + B h₀)
        * ((k₁.board 0 kr₁).ent (x₁ + h₀ : ℕ) (x₁ + h₀ + T : ℕ)
          - (k₂.board 0 kr₂).ent (x₂ + h₀ : ℕ) (x₂ + h₀ + T : ℕ)) = 0 := by
  have b0 : 0 < b := by omega
  have hle : h₀ ≤ b := by
    rcases hb with d | d
    exacts [d.le, d.1.le]
  have L₁ := S₁.facts
  have L₂ := S₂.facts
  have N₁ := S₁.two
  have N₂ := S₂.two
  have P₁ := S₁.placed
  have P₂ := S₂.placed
  have ll₁ : (k₁.board 0 kr₁).l = l₁ := rfl
  have ll₂ : (k₂.board 0 kr₂).l = l₂ := rfl
  have lN : (h.board 0 hreach).l = N := rfl
  have x2' : (x₂ : ZMod b) + T ≠ c := by rwa [← e]
  have land' : (x₂ : ZMod b) + h₀ ≠ 0 := by rwa [← e]
  have x1' : (x₂ : ZMod b) ≠ 0 := by rwa [← e]
  have nd : ∀ p : ℕ, (p : ZMod b) ≠ 0 → ¬b ∣ p := fun p ne d =>
    ne ((ZMod.natCast_eq_zero_iff p b).2 d)
  have closeClass : ∀ n q : ℕ, (n : ZMod b) = c → q ≤ n → (q : ZMod b) ≠ c →
      ((n - q : ℕ) : ZMod b) ≠ 0 := by
    intro n q nc qn qc z
    rw [Nat.cast_sub qn, nc, sub_eq_zero] at z
    exact qc z.symm
  -- both derivatives are that of the word
  have deriv : (k₁.board 0 kr₁).deriv (x₁ + h₀) (l₁ - (x₁ + T)) (l₁ - h₀)
      = (k₂.board 0 kr₂).deriv (x₂ + h₀) (l₂ - (x₂ + T)) (l₂ - h₀) := by
    rcases lt_or_ge h₀ T with q | q
    · have z1 : SkewExistenceAyb.ent k₁.xM (x₁ + h₀) (l₁ - (x₁ + T)) = 0 :=
        kr₁ _ _ (by omega)
      have z2 : SkewExistenceAyb.ent k₂.xM (x₂ + h₀) (l₂ - (x₂ + T)) = 0 :=
        kr₂ _ _ (by omega)
      change (∑ n ∈ Ico 1 l₁, _ * dh n.toPNat' (SkewExistenceAyb.ent k₁.xM _ _))
        = ∑ n ∈ Ico 1 l₂, _ * dh n.toPNat' (SkewExistenceAyb.ent k₂.xM _ _)
      rw [z1, z2, sum_eq_zero, sum_eq_zero]
      all_goals
        intro n _
        rw [show ∀ m : ℕ+, dh m (0 : HField) = 0 from fun m => map_zero (dhHom m), mul_zero]
    have V : ∀ l x : ℕ, (x : ZMod b) = x₁ → x + h₀ + T < l → Valid l b c (h₀ - T) (x + h₀) := by
      intro l x ex fit
      have l1 : ((x + h₀ : ℕ) : ZMod b) ≠ 0 := by rwa [Nat.cast_add, ex]
      exact
        { le := by omega
          fit := by omega
          diag := fun _ => ⟨by omega, by omega, fun _ => nd _ l1⟩
          joint := fun _ _ => nd _ l1 }
    have common : ∀ {X X' : Diagram} {l x : ℕ} {k : Coequal X X' l}
        {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0} {o : ℕ},
        Sub h hreach b c B k kr o → (x : ZMod b) = x₁ → x + h₀ + T < l →
        (k.board 0 kr).deriv (x + h₀) (l - (x + T)) (l - h₀)
          = (h.board 0 hreach).deriv (x₁ + h₀) (N - (x₁ + T)) (N - h₀) := by
      intro X X' l x k kr o S ex fit
      have W : Valid N b c (h₀ - T) (x₁ + h₀) := by
        have := S₁.fit
        exact V N x₁ rfl (by omega)
      have := S.deriv (h₀ - T) (x + h₀) (x₁ + h₀) h₀ (by omega) (V l x ex fit) W
        (by rw [Nat.cast_add, Nat.cast_add, ex]) (by omega) h0 (by omega) (by
          rcases Nat.eq_zero_or_pos T with T0 | T0
          · refine Or.inr ?_
            rw [show x + h₀ - (h₀ - T) = x by omega]
            exact nd _ (by rw [ex]; exact x1)
          · exact Or.inl (by omega))
      rwa [show x + h₀ - (h₀ - T) = x + T by omega,
        show x₁ + h₀ - (h₀ - T) = x₁ + T by omega] at this
    rw [common S₁ rfl fit₁, common S₂ e.symm fit₂]
  -- the strict strips
  have opening : ∀ u : ℕ, 0 < T ∨ 0 < u →
      (k₁.board 0 kr₁).ent ((h₀ : ℤ) - T - u) h₀
        = (k₂.board 0 kr₂).ent ((h₀ : ℤ) - T - u) h₀ := by
    intro u strict
    rcases lt_or_ge ((h₀ : ℤ) - T - u) 0 with q | q
    · rw [ent_neg q, ent_neg q]
    obtain ⟨p, hp⟩ : ∃ p : ℕ, (h₀ : ℤ) - T - u = p := ⟨((h₀ : ℤ) - T - u).toNat, by omega⟩
    rw [hp, board_nat (by omega), board_nat (by omega), S₁.opening p h₀ (by omega) hle,
      S₂.opening p h₀ (by omega) hle]
  have closing : ∀ u : ℕ, 0 < T ∨ 0 < u →
      (k₁.board 0 kr₁).ent ((l₁ : ℤ) - h₀) ((l₁ : ℤ) - h₀ + T + u)
        = (k₂.board 0 kr₂).ent ((l₂ : ℤ) - h₀) ((l₂ : ℤ) - h₀ + T + u) := by
    intro u strict
    rcases lt_or_ge (h₀ : ℤ) (T + u) with q | q
    · rw [ent_past (by rw [ll₁]; omega), ent_past (by rw [ll₂]; omega)]
    obtain ⟨p, hp⟩ : ∃ p : ℕ, p + T + u = h₀ := ⟨h₀ - T - u, by omega⟩
    have turned : ∀ {X X' : Diagram} {l : ℕ} {k : Coequal X X' l}
        {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0} {o : ℕ},
        Sub h hreach b c B k kr o → h₀ + p ≤ l →
        (k.board 0 kr).ent ((l : ℤ) - h₀) ((l : ℤ) - h₀ + T + u)
          = SkewExistenceAyb.ent (cM h.rot.left h.rot.span_left) p (N - h₀) := by
      intro X X' l k kr o S fit
      rw [show (l : ℤ) - h₀ = ((l - h₀ : ℕ) : ℤ) by omega,
        show ((l - h₀ : ℕ) : ℤ) + T + u = ((l - p : ℕ) : ℤ) by omega,
        board_nat (by omega), show l - (l - p) = p by omega,
        ← cM_rotate_ent k.left k.span_left k.rot.left k.rot.span_left]
      exact S.closing p h₀ (by omega) hle
    rw [turned S₁ (by omega), turned S₂ (by omega)]
  -- the terms of positive grade
  have term : ∀ u, 0 < u → u + T < b →
      (k₁.board 0 kr₁).armsZ (x₁ : ℕ) T h₀ (x₁ + h₀) (x₁ + T) u
        = (k₂.board 0 kr₂).armsZ (x₂ : ℕ) T h₀ (x₂ + h₀) (x₂ + T) u := by
    intro u u0 uT
    have fixed₁ : (k₁.board 0 kr₁).arm u (l₁ - (x₁ + T))
          * (k₁.board 0 kr₁).ent ((h₀ : ℤ) - T - u) h₀
        = (k₂.board 0 kr₂).arm u (l₂ - (x₂ + T))
          * (k₂.board 0 kr₂).ent ((h₀ : ℤ) - T - u) h₀ := by
      rw [opening u (Or.inr u0)]
      rcases lt_or_ge ((h₀ : ℤ) - T - u) 1 with q | q
      · have : (k₂.board 0 kr₂).ent ((h₀ : ℤ) - T - u) h₀ = 0 := by
          rcases lt_or_ge ((h₀ : ℤ) - T - u) 0 with q' | q'
          · exact ent_neg q'
          rw [show (h₀ : ℤ) - T - u = ((0 : ℕ) : ℤ) by omega, board_nat (by omega)]
          exact ent_cM_row_zero k₂.left k₂.span_left _
        rw [this, mul_zero, mul_zero]
      rw [placed_arm P₁ P₂ (v := u) (x := l₁ - (x₁ + T)) (y := l₂ - (x₂ + T)) (by omega)
        (by
          rw [ll₁]
          exact
            { le := by omega
              fit := by omega
              diag := fun z => by omega
              joint := fun _ _ => nd _ (closeClass l₁ _ L₁.span (by omega)
                (by rwa [Nat.cast_add])) })
        (by
          rw [ll₂]
          exact
            { le := by omega
              fit := by omega
              diag := fun z => by omega
              joint := fun _ _ => nd _ (closeClass l₂ _ L₂.span (by omega)
                (by rwa [Nat.cast_add])) })
        (by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega),
            show (l₁ : ZMod b) = c from L₁.span, show (l₂ : ZMod b) = c from L₂.span,
            Nat.cast_add, Nat.cast_add, e])]
    have fixed₂ : (k₁.board 0 kr₁).arm u (x₁ + h₀)
          * (k₁.board 0 kr₁).ent ((l₁ : ℤ) - h₀) ((l₁ : ℤ) - h₀ + T + u)
        = (k₂.board 0 kr₂).arm u (x₂ + h₀)
          * (k₂.board 0 kr₂).ent ((l₂ : ℤ) - h₀) ((l₂ : ℤ) - h₀ + T + u) := by
      rw [closing u (Or.inr u0)]
      rcases lt_or_ge (h₀ : ℤ) (T + u + 1) with q | q
      · have : (k₂.board 0 kr₂).ent ((l₂ : ℤ) - h₀) ((l₂ : ℤ) - h₀ + T + u) = 0 := by
          rcases lt_or_ge (h₀ : ℤ) (T + u) with q' | q'
          · exact ent_past (by rw [ll₂]; omega)
          rw [show (l₂ : ℤ) - h₀ = ((l₂ - h₀ : ℕ) : ℤ) by omega,
            show ((l₂ - h₀ : ℕ) : ℤ) + T + u = (l₂ : ℤ) by omega, board_nat le_rfl,
            Nat.sub_self]
          exact ent_cM_col_zero k₂.left k₂.span_left _
        rw [this, mul_zero, mul_zero]
      rw [placed_arm P₁ P₂ (v := u) (x := x₁ + h₀) (y := x₂ + h₀) (by omega)
        (by
          rw [ll₁]
          exact
            { le := by omega
              fit := by omega
              diag := fun z => by omega
              joint := fun _ _ => nd _ (by rwa [Nat.cast_add]) })
        (by
          rw [ll₂]
          exact
            { le := by omega
              fit := by omega
              diag := fun z => by omega
              joint := fun _ _ => nd _ (by rwa [Nat.cast_add]) })
        (by rw [Nat.cast_add, Nat.cast_add, e])]
    have x2m : 0 < c → u = b - c → (h₀ : ZMod b) = c →
        (k₁.board 0 kr₁).armsZ (x₁ : ℕ) T h₀ (x₁ + h₀) (x₁ + T) u
          = (k₂.board 0 kr₂).armsZ (x₂ : ℕ) T h₀ (x₂ + h₀) (x₂ + T) u := by
      intro c0 uc hc
      have m := (ZMod.natCast_eq_natCast_iff _ _ _).1 hc
      unfold Nat.ModEq at m
      rw [Nat.mod_eq_of_lt cb] at m
      have hc' : h₀ = c := by
        rcases hle.lt_or_eq with q | q
        · rwa [Nat.mod_eq_of_lt q] at m
        · rw [q, Nat.mod_self] at m
          omega
      subst h₀
      subst u
      obtain ⟨V, ⟨e1, e2⟩, ⟨e3, e4⟩, nz⟩ := joint_entries (h := h) (hreach := hreach) L cb least
        S₁ S₂ H bA AN bdA cutA bC CN bdC cutC e c0 (by omega) x2 land fit₁ fit₂ outer₁ outer₂
      have arms : V ≠ 0 →
          (k₁.board 0 kr₁).arm (b - c) (x₁ + c) = (k₂.board 0 kr₂).arm (b - c) (x₂ + c) ∧
          (k₁.board 0 kr₁).arm (b - c) (l₁ - (x₁ + T))
            = (k₂.board 0 kr₂).arm (b - c) (l₂ - (x₂ + T)) := by
        intro v
        obtain ⟨⟨q1, q2⟩, q3, q4⟩ := nz v
        refine ⟨placed_arm P₁ P₂ (by omega) ?_ ?_ (by rw [Nat.cast_add, Nat.cast_add, e]),
          placed_arm P₁ P₂ (by omega) ?_ ?_ (by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega),
              show (l₁ : ZMod b) = c from L₁.span, show (l₂ : ZMod b) = c from L₂.span,
              Nat.cast_add, Nat.cast_add, e])⟩
        · rw [ll₁]
          exact
            { le := by omega
              fit := by omega
              diag := fun z => by omega
              joint := fun _ _ => nd _ (by rwa [Nat.cast_add]) }
        · rw [ll₂]
          exact
            { le := by omega
              fit := by omega
              diag := fun z => by omega
              joint := fun _ _ => nd _ (by rwa [Nat.cast_add]) }
        · rw [ll₁]
          exact
            { le := by omega
              fit := by omega
              diag := fun z => by omega
              joint := fun _ _ => nd _ (closeClass l₁ _ L₁.span (by omega)
                (by rwa [Nat.cast_add])) }
        · rw [ll₂]
          exact
            { le := by omega
              fit := by omega
              diag := fun z => by omega
              joint := fun _ _ => nd _ (closeClass l₂ _ L₂.span (by omega)
                (by rwa [Nat.cast_add])) }
      unfold Board.armsZ
      rw [show (k₁.board 0 kr₁).e = 0 from rfl, show (k₂.board 0 kr₂).e = 0 from rfl, ll₁, ll₂,
        Nat.cast_zero,
        show ((x₁ + T : ℕ) : ℤ) + c - 0 + (b - c : ℕ)
          = ((x₁ + T + c + (b - c) : ℕ) : ℤ) by push_cast; ring,
        show ((x₂ + T : ℕ) : ℤ) + c - 0 + (b - c : ℕ)
          = ((x₂ + T + c + (b - c) : ℕ) : ℤ) by push_cast; ring,
        e1, e2, e3, e4, fixed₁, fixed₂]
      by_cases v : V = 0
      · rw [v]
        ring
      obtain ⟨m1, m2⟩ := arms v
      rw [m1, m2]
      ring
    by_cases exc : 0 < c ∧ u = b - c ∧ (h₀ : ZMod b) = c
    · exact x2m exc.1 exc.2.1 exc.2.2
    have c₁ := moving_entries (h := k₁) (hreach := kr₁) (x := x₁) (h₀ := h₀) (T := T) L₁ cb
      (by omega) least hle outer₁
    have c₂ := moving_entries (h := k₂) (hreach := kr₂) (x := x₂) (h₀ := h₀) (T := T) L₂ cb
      (by omega) least hle outer₂
    have m1 := first_moving (h := h) (hreach := hreach) (u := u) P₁ P₂ H bA AN bdA cutA e x1 x2
      land (by rw [ll₁]; exact fit₁) (by rw [ll₂]; exact fit₂) u0 uT
      (fun q s => by
        rw [board_nat (by omega), c₁.1 (x₁ - u) (by omega) (by omega) s x2]
        exact S₁.entries _ _ (by omega) (by omega))
      (fun q s => by
        rw [board_nat (by omega), c₂.1 (x₂ - u) (by omega) (by omega) s x2']
        exact S₂.entries _ _ (by omega) (by omega))
      exc
    have m2 := second_moving (h := h) (hreach := hreach) (u := u) L P₁ P₂ H bC CN bdC cutC e x2
      land (by rw [ll₁]; exact fit₁) (by rw [ll₂]; exact fit₂) u0 uT
      (fun q s => by
        rw [ll₁] at q
        rw [board_nat q, c₁.2 (x₁ + T + h₀ + u) (by omega) (by omega) land s]
        exact S₁.entries _ _ (by omega) q)
      (fun q s => by
        rw [ll₂] at q
        rw [board_nat q, c₂.2 (x₂ + T + h₀ + u) (by omega) (by omega) land' s]
        exact S₂.entries _ _ (by omega) q)
      exc
    rw [ll₁, ll₂] at m1 m2
    unfold Board.armsZ
    rw [show (k₁.board 0 kr₁).e = 0 from rfl, show (k₂.board 0 kr₂).e = 0 from rfl, ll₁, ll₂,
      Nat.cast_zero,
      show ((x₁ + T : ℕ) : ℤ) + h₀ - 0 + u = ((x₁ + T + h₀ + u : ℕ) : ℤ) by push_cast; ring,
      show ((x₂ + T : ℕ) : ℤ) + h₀ - 0 + u = ((x₂ + T + h₀ + u : ℕ) : ℤ) by push_cast; ring,
      m1, m2, fixed₁, fixed₂]
  have higher : ∑ u ∈ Ico 1 ((k₁.board 0 kr₁).l + 1),
        (k₁.board 0 kr₁).armsZ (x₁ : ℕ) T h₀ (x₁ + h₀) (x₁ + T) u
      = ∑ u ∈ Ico 1 ((k₂.board 0 kr₂).l + 1),
        (k₂.board 0 kr₂).armsZ (x₂ : ℕ) T h₀ (x₂ + h₀) (x₂ + T) u := by
    rw [ll₁, ll₂, ← sum_subset (Ico_subset_Ico_right (show b - T ≤ l₁ + 1 by omega)),
      ← sum_subset (Ico_subset_Ico_right (show b - T ≤ l₂ + 1 by omega))]
    · refine sum_congr rfl fun u hu => ?_
      rw [mem_Ico] at hu
      exact term u (by omega) (by omega)
    · intro u hu hu'
      rw [mem_Ico] at hu hu'
      exact large_grade_zero (h := k₂) (hreach := kr₂) L₂ cb (by omega) least hle h0 Tb fit₂ x2'
        land' outer₂ (by omega)
    · intro u hu hu'
      rw [mem_Ico] at hu hu'
      exact large_grade_zero (h := k₁) (hreach := kr₁) L₁ cb (by omega) least hle h0 Tb fit₁ x2
        land outer₁ (by omega)
  have o : (k₁.board 0 kr₁).ent ((h₀ : ℤ) - T) h₀ = (k₂.board 0 kr₂).ent ((h₀ : ℤ) - T) h₀ := by
    rcases Nat.eq_zero_or_pos T with T0 | T0
    · have d := (diagonal.resolve_left (by omega)).1
      rwa [T0, Nat.cast_zero, sub_zero]
    have := opening 0 (Or.inl T0)
    rwa [Nat.cast_zero, sub_zero] at this
  have q : (k₁.board 0 kr₁).ent ((l₁ : ℤ) - h₀) ((l₁ : ℤ) - h₀ + T)
      = (k₂.board 0 kr₂).ent ((l₂ : ℤ) - h₀) ((l₂ : ℤ) - h₀ + T) := by
    rcases Nat.eq_zero_or_pos T with T0 | T0
    · have d := (diagonal.resolve_left (by omega)).2
      rwa [T0, Nat.cast_zero, add_zero, add_zero]
    have := closing 0 (Or.inl T0)
    rwa [Nat.cast_zero, add_zero, add_zero] at this
  exact two_domain_identity (B₁ := k₁.board 0 kr₁) (B₂ := k₂.board 0 kr₂) L₁ L₂ e x0 y0 x2 h0
    hb (by rw [ll₁]; exact fit₁) (by rw [ll₂]; exact fit₂) land (by rw [ll₁, ll₂]; exact deriv)
    (by rw [o]) (by rw [ll₁, ll₂, q]) higher

/-- A left extension to an opening-phase site has multiplier zero. -/
theorem mulL_mixed {k : Coequal D D' l}
    {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
    (L : LowerFacts (k.board 0 kr) b c B) (s0 : 0 < s) (sb : s < b)
    (e : (y : ZMod b) = s) (y0 : 0 < y) (yl : y < l) (sl : s < l) :
    mulL k kr s y = 0 := by
  have ll : (k.board 0 kr).l = l := rfl
  have nd : ¬b ∣ s := fun d => by have := Nat.le_of_dvd s0 d; omega
  have sy : s ≤ y := by
    have m := (ZMod.natCast_eq_natCast_iff _ _ _).1 e
    unfold Nat.ModEq at m
    rw [Nat.mod_eq_of_lt sb] at m
    exact m ▸ Nat.mod_le y b
  have ndy : ¬b ∣ y := fun d => nd ((ZMod.natCast_eq_zero_iff s b).1
    (e ▸ (ZMod.natCast_eq_zero_iff y b).2 d))
  rw [← mulL_self (h := k) (hreach := kr) (x := s) sl.le]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  rw [arm_congr L (v := u) (i := y) (i' := s) (by omega)
    (by
      rw [ll]
      exact
        { le := by omega
          fit := by omega
          diag := fun _ => ⟨y0, yl, fun _ => ndy⟩
          joint := fun _ _ => ndy })
    (by
      rw [ll]
      exact
        { le := by omega
          fit := by omega
          diag := fun _ => ⟨s0, sl, fun _ => nd⟩
          joint := fun _ _ => nd }) e]

/-- A right multiplier is the left one at the reflected position. -/
theorem mulR_eq {k : Coequal D D' l}
    {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0} {j : ℕ} (jl : j ≤ l) :
    mulR k kr s j = -mulL k kr s (l - j) := by
  have ll : (k.board 0 kr).l = l := rfl
  have e0 : (k.board 0 kr).e = 0 := rfl
  rw [mulR, mulL, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [(k.board 0 kr).arm_skew (u := u) (i := j + u) (j := l - j) (by rw [e0, ll]; omega), mul_neg]

/-- The left multipliers of two domains agree below the class of the position. -/
theorem mulL_domains (S₁ : Sub h hreach b c B k₁ kr₁ a₁) (S₂ : Sub h hreach b c B k₂ kr₂ a₂)
    (sb : s < b) {y₁ y₂ : ℕ} (e : (y₁ : ZMod b) = y₂) (p : (y₁ : ZMod b) ≠ 0) (s1 : s ≤ y₁)
    (s2 : s ≤ y₂) (f1 : y₁ < l₁) (f2 : y₂ < l₂) : mulL k₁ kr₁ s y₁ = mulL k₂ kr₂ s y₂ := by
  have nd : ∀ p : ℕ, (p : ZMod b) ≠ 0 → ¬b ∣ p := fun p ne d =>
    ne ((ZMod.natCast_eq_zero_iff p b).2 d)
  have n1 := nd _ p
  have n2 := nd y₂ (by rwa [← e])
  have ws : ∀ {X X' : Diagram} {l : ℕ} {k : Coequal X X' l}
      {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0} {o : ℕ},
      Sub h hreach b c B k kr o → ∀ m < b, compW k m = compW h m := by
    intro X X' l k kr o S m mb
    have unit : ∀ {P Q : Diagram} (hP : IsConnectedSkew P) (hQ : IsConnectedSkew Q),
        (∀ t < b, uA hP t = uA hQ t) → ∀ t < b, coeff t (uS hP) = coeff t (uS hQ) := by
      intro P Q hP hQ q t tb
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, q t tb]
    have u1 := unit h.left k.left S.units.left
    have u2 := unit _ _ S.units.right
    have prod : ∀ t < b, coeff t (wS k.left) = coeff t (wS h.left) := by
      intro t tb
      unfold wS
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine sum_congr rfl fun q hq => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      rw [u1 q.1 (by omega), u2 q.2 (by omega)]
    unfold compW
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun q hq => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    rw [prod q.1 (by omega)]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  have ll₁ : (k₁.board 0 kr₁).l = l₁ := rfl
  have ll₂ : (k₂.board 0 kr₂).l = l₂ := rfl
  rw [ws S₁ _ (by omega), ws S₂ _ (by omega),
    placed_arm S₁.placed S₂.placed (v := u) (x := y₁) (y := y₂) (by omega)
      (by
        rw [ll₁]
        exact
          { le := by omega
            fit := by omega
            diag := fun _ => ⟨Nat.pos_of_ne_zero fun z => n1 (by rw [z]; exact dvd_zero _), f1,
              fun _ => n1⟩
            joint := fun _ _ => n1 })
      (by
        rw [ll₂]
        exact
          { le := by omega
            fit := by omega
            diag := fun _ => ⟨Nat.pos_of_ne_zero fun z => n2 (by rw [z]; exact dvd_zero _), f2,
              fun _ => n2⟩
            joint := fun _ _ => n2 }) e]

/-- **`eq:cut-difference`, second identity, for placements in any two domains**, diagonal entries
included. -/
theorem sub_second (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (S₁ : Sub h hreach b c B k₁ kr₁ a₁)
    (S₂ : Sub h hreach b c B k₂ kr₂ a₂) (H : Translates h b c T) (bA : b ≤ A) (AN : A ≤ N - b)
    (bdA : b ∣ A) (cutA : heightB F (A - 1) = 1) (bC : b ≤ C) (CN : C ≤ N - b)
    (bdC : b ∣ N - C) (cutC : heightB F C = 1) (e : (x₁ : ZMod b) = x₂) (Tb : T < b)
    (x1 : (x₁ : ZMod b) ≠ 0) (x2 : (x₁ : ZMod b) + T ≠ c) (fit₁ : x₁ + T < l₁)
    (fit₂ : x₂ + T < l₂)
    (outer₁ : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l₁ →
      b + c < l' → ¬(a' < x₁ ∧ x₁ + T < a' + l'))
    (outer₂ : ∀ a' l', IsPositiveItem (wordX E) (wordY E) a' (a' + l') → a' + l' < l₂ →
      b + c < l' → ¬(a' < x₂ ∧ x₂ + T < a' + l')) :
    (B x₁ + B ((x₁ : ZMod b) + T))
      * ((k₁.board 0 kr₁).ent x₁ (x₁ + T : ℕ) - (k₂.board 0 kr₂).ent x₂ (x₂ + T : ℕ)) = 0 := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have x1' : (x₂ : ZMod b) ≠ 0 := by rwa [← e]
  have x2' : (x₂ : ZMod b) + T ≠ c := by rwa [← e]
  have nd : ∀ p : ℕ, (p : ZMod b) ≠ 0 → ¬b ∣ p := fun p ne d =>
    ne ((ZMod.natCast_eq_zero_iff p b).2 d)
  have pos : ∀ p : ℕ, (p : ZMod b) ≠ 0 → 0 < p := fun p ne =>
    Nat.pos_of_ne_zero fun z => ne (by rw [z, Nat.cast_zero])
  have same : x₁ % b = x₂ % b := (ZMod.natCast_eq_natCast_iff _ _ _).1 e
  have le1 := Nat.mod_le x₁ b
  have le2 := Nat.mod_le x₂ b
  have s0 : 0 < x₁ % b := Nat.pos_of_ne_zero fun z =>
    x1 ((ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero z))
  -- the identity in one domain
  have one : ∀ {X X' : Diagram} {l x o : ℕ} {k : Coequal X X' l}
      {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0},
      Sub h hreach b c B k kr o → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c → x + T < l →
      (∀ a' l', IsPositiveItem (wordX X) (wordY X) a' (a' + l') → a' + l' < l → b + c < l' →
        ¬(a' < x ∧ x + T < a' + l')) →
      -((B ((x : ZMod b) + T) + B x) * (k.board 0 kr).ent x (x + T : ℕ))
        - ∑ s ∈ Ico 1 (b - T), (mulR k kr s (x + T) * domEntry (b + c) X k.left x (x + T + s)
          + mulL k kr s x * domEntry (b + c) X k.left (x - s) (x + T))
        = if T = 0 then B x + B x ^ 2 else 0 := by
    intro X X' l x o k kr S y1 y2 fit outer
    have Lk := S.facts
    have N' := S.two
    have diag : ∀ p : ℕ, 0 < p → p < l → (p : ZMod b) ≠ 0 → (k.board 0 kr).arm 0 p = B p :=
      fun p p0 pl p1 => Lk.diag p p0 pl fun _ => nd p p1
    have W : compW k 0 = 1 := compW_zero k
    have m0 : mulR k kr 0 (x + T) = B ((x : ZMod b) + T) := by
      rw [mulR, range_one, sum_singleton, Nat.sub_self, W, one_mul, Nat.add_zero,
        Lk.diag (x + T) (by have := pos x y1; omega) fit (fun c0 => nd _ (by
          rw [Nat.cast_add]
          intro z
          exact y2 (by rw [z, c0, Nat.cast_zero]))), Nat.cast_add]
    have m1 : mulL k kr 0 x = B x := by
      rw [mulL, range_one, sum_singleton, Nat.sub_self, W, one_mul,
        diag x (pos x y1) (by omega) y1]
    have main := idempotence_dom (h := k) (hreach := kr) Lk cb (by omega) least Tb (by omega) y1
      y2 outer
    have peel : ∀ f : ℕ → HField, ∑ s ∈ range (b - T), f s = f 0 + ∑ s ∈ Ico 1 (b - T), f s :=
      fun f => by rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [peel] at main
    rw [m0, m1, Nat.sub_zero, Nat.add_zero] at main
    have entry : domEntry (b + c) X k.left x (x + T) = (k.board 0 kr).ent x (x + T : ℕ) := by
      rw [kernel_eq_dom_of_covers (h := k) (hreach := kr) Lk cb least y1 y2 outer le_rfl le_rfl,
        board_nat (by omega)]
    rw [entry, diag x (pos x y1) (by omega) y1] at main
    rw [sum_add_distrib, ← main]
    ring
  have I1 := one S₁ x1 x2 fit₁ outer₁
  have I2 := one S₂ x1' x2' fit₂ outer₂
  have terms : ∑ s ∈ Ico 1 (b - T), (mulR k₁ kr₁ s (x₁ + T)
          * domEntry (b + c) D k₁.left x₁ (x₁ + T + s)
        + mulL k₁ kr₁ s x₁ * domEntry (b + c) D k₁.left (x₁ - s) (x₁ + T))
      = ∑ s ∈ Ico 1 (b - T), (mulR k₂ kr₂ s (x₂ + T)
          * domEntry (b + c) E k₂.left x₂ (x₂ + T + s)
        + mulL k₂ kr₂ s x₂ * domEntry (b + c) E k₂.left (x₂ - s) (x₂ + T)) := by
    refine sum_congr rfl fun s hs => ?_
    rw [mem_Ico] at hs
    have N₁ := S₁.two
    have N₂ := S₂.two
    have F1 := S₁.fit
    have F2 := S₂.fit
    have O1 := (ZMod.natCast_eq_zero_iff _ _).2 S₁.offset
    have O2 := (ZMod.natCast_eq_zero_iff _ _).2 S₂.offset
    have l1c : (l₁ : ZMod b) = c := S₁.facts.span
    have l2c : (l₂ : ZMod b) = c := S₂.facts.span
    have Nc : (N : ZMod b) = c := L.span
    -- entries of a domain in terms of those of the word
    have past : ∀ {X X' : Diagram} {l o x j : ℕ} {k : Coequal X X' l}
        {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0},
        Sub h hreach b c B k kr o → l < j → domEntry (b + c) X k.left x j = 0 := by
      intro X X' l o x j k kr S q
      rw [domEntry_root k.left k.span_left fun a' l' w => by
          have := w.2.1
          have := w.2.2.2.2
          rw [k.span_left] at *
          omega, Nat.sub_eq_zero_of_le q.le]
      exact ent_cM_col_zero k.left k.span_left _
    -- the right extension
    have right : mulR k₁ kr₁ s (x₁ + T) * domEntry (b + c) D k₁.left x₁ (x₁ + T + s)
        = mulR k₂ kr₂ s (x₂ + T) * domEntry (b + c) E k₂.left x₂ (x₂ + T + s) := by
      rw [mulR_eq (by omega), mulR_eq (by omega)]
      by_cases mix : ((x₁ + T + s : ℕ) : ZMod b) = c
      · have z : ∀ {X X' : Diagram} {l o x : ℕ} {k : Coequal X X' l}
            {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0},
            Sub h hreach b c B k kr o → (x : ZMod b) = x₁ → x + T < l →
            mulL k kr s (l - (x + T)) = 0 := by
          intro X X' l o x k kr S ex fit
          have N' := S.two
          refine mulL_mixed S.facts (by omega) (by omega) ?_ (by omega) (by
            have : 0 < x + T := by
              have := pos x (by rw [ex]; exact x1)
              omega
            omega) (by omega)
          rw [Nat.cast_sub fit.le, show (l : ZMod b) = c from S.facts.span, ← mix]
          simp only [Nat.cast_add, ex]
          ring
        rw [z S₁ rfl fit₁, z S₂ e.symm fit₂, neg_zero, zero_mul, zero_mul]
      have mix2 : ((x₂ + T + s : ℕ) : ZMod b) ≠ c := by
        simpa only [Nat.cast_add, ← e] using mix
      by_cases pt : ∃ d, d < T + s ∧ ((x₁ + d : ℕ) : ZMod b) = c
      · obtain ⟨d, ds, dc⟩ := pt
        have z : ∀ {X X' : Diagram} {l o x : ℕ} {k : Coequal X X' l}
            {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0},
            Sub h hreach b c B k kr o → (x : ZMod b) = x₁ →
            domEntry (b + c) X k.left x (x + T + s) = 0 := by
          intro X X' l o x k kr S ex
          rcases lt_or_ge l (x + T + s) with q | q
          · exact past S q
          have oz := (ZMod.natCast_eq_zero_iff _ _).2 S.offset
          have Fk := S.fit
          have m : ((x + T + s : ℕ) : ZMod b) ≠ c := by
            simpa only [Nat.cast_add, ex] using mix
          have cast : ((o + x : ℕ) : ZMod b) = x₁ := by rw [Nat.cast_add, oz, zero_add, ex]
          have fit : o + x + (T + s) < N := by
            refine lt_of_le_of_ne (by omega) fun q' => m ?_
            have : ((o + x + (T + s) : ℕ) : ZMod b) = c := by rw [q', Nc]
            rw [show o + x + (T + s) = o + (x + T + s) by omega, Nat.cast_add, oz,
              zero_add] at this
            exact this
          rw [S.entries _ _ (by omega) q, show o + (x + T + s) = o + x + (T + s) by omega]
          refine dom_zero_closing L H (by omega) (by omega) (by rwa [cast]) ?_ fit bC CN bdC
            cutC (z := o + x + d) (by omega) (by omega) ?_
          · rw [cast]
            intro q'
            refine mix ?_
            rw [← q']
            push_cast
            ring
          · rw [Nat.cast_add, cast, ← dc, Nat.cast_add]
        rw [z S₁ rfl, z S₂ e.symm, mul_zero, mul_zero]
      have inside : ∀ l x : ℕ, (l : ZMod b) = c → (x : ZMod b) = x₁ → x + T < l →
          x + T + s ≤ l := by
        intro l x lc ex fit
        by_contra q
        refine pt ⟨l - x, by omega, ?_⟩
        rw [Nat.cast_add, ← ex, ← Nat.cast_add, show x + (l - x) = l by omega, lc]
      have q1 := inside l₁ x₁ l1c rfl fit₁
      have q2 := inside l₂ x₂ l2c e.symm fit₂
      have close : ∀ l x : ℕ, (l : ZMod b) = c → (x : ZMod b) = x₁ → x + T < l →
          ((l - (x + T) : ℕ) : ZMod b) = c - x₁ - T := by
        intro l x lc ex fit
        rw [Nat.cast_sub fit.le, lc, Nat.cast_add, ex]
        ring
      have priv : ((l₁ - (x₁ + T) : ℕ) : ZMod b) ≠ 0 := by
        rw [close l₁ x₁ l1c rfl fit₁]
        intro z
        exact x2 (by linear_combination -z)
      have mulEq := mulL_domains (s := s) S₁ S₂ (by omega) (y₁ := l₁ - (x₁ + T))
        (y₂ := l₂ - (x₂ + T)) (by rw [close l₁ x₁ l1c rfl fit₁, close l₂ x₂ l2c e.symm fit₂])
        priv (by omega) (by omega) (by
          have := pos x₁ x1
          omega) (by
          have := pos x₂ x1'
          omega)
      have entry : domEntry (b + c) D k₁.left x₁ (x₁ + T + s)
          = domEntry (b + c) E k₂.left x₂ (x₂ + T + s) := by
        rw [S₁.entries _ _ (by omega) q1, S₂.entries _ _ (by omega) q2,
          show a₁ + (x₁ + T + s) = a₁ + x₁ + (T + s) by omega,
          show a₂ + (x₂ + T + s) = a₂ + x₂ + (T + s) by omega]
        have cast1 : ((a₁ + x₁ : ℕ) : ZMod b) = x₁ := by rw [Nat.cast_add, O1, zero_add]
        have cast2 : ((a₂ + x₂ : ℕ) : ZMod b) = x₁ := by rw [Nat.cast_add, O2, zero_add, e]
        have fitr : ∀ o x l : ℕ, x + T + s ≤ l → o + l ≤ N →
            ((o + x + (T + s) : ℕ) : ZMod b) ≠ c → o + x + (T + s) < N := by
          intro o x l q F m
          refine lt_of_le_of_ne (by omega) fun q' => m ?_
          rw [q', Nc]
        have m1 : ((a₁ + x₁ + (T + s) : ℕ) : ZMod b) ≠ c := by
          rw [Nat.cast_add, cast1]
          intro q'
          refine mix ?_
          rw [← q']
          push_cast
          ring
        have m2 : ((a₂ + x₂ + (T + s) : ℕ) : ZMod b) ≠ c := by
          rw [Nat.cast_add, cast2]
          intro q'
          refine mix ?_
          rw [← q']
          push_cast
          ring
        refine dom_translate H (by omega) (by omega) (by rw [cast1, cast2]) (by rwa [cast1]) ?_
          (fitr a₁ x₁ l₁ q1 F1 m1) (fitr a₂ x₂ l₂ q2 F2 m2)
        rw [cast1]
        intro q'
        refine mix ?_
        rw [← q']
        push_cast
        ring
      rw [mulEq, entry]
    -- the left extension
    have left : mulL k₁ kr₁ s x₁ * domEntry (b + c) D k₁.left (x₁ - s) (x₁ + T)
        = mulL k₂ kr₂ s x₂ * domEntry (b + c) E k₂.left (x₂ - s) (x₂ + T) := by
      have sb : s < b := by omega
      rcases lt_trichotomy (x₁ % b) s with q | q | q
      · have z : ∀ {X X' : Diagram} {l o x : ℕ} {k : Coequal X X' l}
            {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0},
            Sub h hreach b c B k kr o → x % b = x₁ % b → (x : ZMod b) = x₁ → x + T < l →
            domEntry (b + c) X k.left (x - s) (x + T) = 0 := by
          intro X X' l o x k kr S ex ex' fit
          rcases lt_or_ge x s with q' | q'
          · rw [Nat.sub_eq_zero_of_le q'.le, domEntry_opening]
          have oz := (ZMod.natCast_eq_zero_iff _ _).2 S.offset
          have Fk := S.fit
          have dm := Nat.mod_add_div x b
          have start : ((x - s : ℕ) : ZMod b) ≠ 0 := by
            intro z
            rw [Nat.cast_sub q', sub_eq_zero] at z
            have m := (ZMod.natCast_eq_natCast_iff _ _ _).1 z
            unfold Nat.ModEq at m
            rw [Nat.mod_eq_of_lt sb] at m
            omega
          have cast : ((o + (x - s) : ℕ) : ZMod b) = ((x - s : ℕ) : ZMod b) := by
            rw [Nat.cast_add, oz, zero_add]
          rw [S.entries _ _ (by omega) fit.le,
            show o + (x + T) = o + (x - s) + (T + s) by omega]
          refine dom_zero_opening H (by omega) (by omega) (by rwa [cast]) ?_ (by omega) bA AN
            bdA cutA (z := o + b * (x / b)) (by omega) (by omega)
            (Nat.dvd_add S.offset (Nat.dvd_mul_right _ _))
          rw [cast, Nat.cast_sub q', Nat.cast_add, ex',
            show (x₁ : ZMod b) - s + (T + s) = x₁ + T by ring]
          exact x2
        rw [z S₁ rfl rfl fit₁, z S₂ same.symm e.symm fit₂, mul_zero, mul_zero]
      · have z : ∀ {X X' : Diagram} {l o x : ℕ} {k : Coequal X X' l}
            {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0},
            Sub h hreach b c B k kr o → x % b = x₁ % b → 0 < x → x + T < l →
            mulL k kr s x = 0 := by
          intro X X' l o x k kr S ex x0 fit
          have N' := S.two
          refine mulL_mixed S.facts (by omega) sb ?_ x0 (by omega) (by omega)
          rw [← q, ← ex, ZMod.natCast_mod]
        rw [z S₁ rfl (pos x₁ x1) fit₁, z S₂ same.symm (pos x₂ x1') fit₂, zero_mul, zero_mul]
      · have s1 : s ≤ x₁ := by omega
        have s2 : s ≤ x₂ := by omega
        have mulEq := mulL_domains (s := s) S₁ S₂ sb (y₁ := x₁) (y₂ := x₂) e x1 s1 s2
          (by omega) (by omega)
        have start : ∀ x : ℕ, x % b = x₁ % b → (x : ZMod b) = x₁ → s ≤ x →
            ((x - s : ℕ) : ZMod b) ≠ 0 := by
          intro x ex ex' sx z
          rw [Nat.cast_sub sx, sub_eq_zero] at z
          have m := (ZMod.natCast_eq_natCast_iff _ _ _).1 z
          unfold Nat.ModEq at m
          rw [Nat.mod_eq_of_lt sb] at m
          omega
        have st1 := start x₁ rfl rfl s1
        have entry : domEntry (b + c) D k₁.left (x₁ - s) (x₁ + T)
            = domEntry (b + c) E k₂.left (x₂ - s) (x₂ + T) := by
          rw [S₁.entries _ _ (by omega) fit₁.le, S₂.entries _ _ (by omega) fit₂.le,
            show a₁ + (x₁ + T) = a₁ + (x₁ - s) + (T + s) by omega,
            show a₂ + (x₂ + T) = a₂ + (x₂ - s) + (T + s) by omega]
          have cast1 : ((a₁ + (x₁ - s) : ℕ) : ZMod b) = (x₁ : ZMod b) - s := by
            rw [Nat.cast_add, O1, zero_add, Nat.cast_sub s1]
          have cast2 : ((a₂ + (x₂ - s) : ℕ) : ZMod b) = (x₁ : ZMod b) - s := by
            rw [Nat.cast_add, O2, zero_add, Nat.cast_sub s2, e]
          have fitr : ∀ o x l : ℕ, x + T < l → o + l ≤ N → s ≤ x →
              o + (x - s) + (T + s) < N := by
            intro o x l f F sx
            omega
          refine dom_translate H (by omega) (by omega) (by rw [cast1, cast2])
            (by rw [cast1, ← Nat.cast_sub s1]; exact st1) ?_ (fitr a₁ x₁ l₁ fit₁ F1 s1)
            (fitr a₂ x₂ l₂ fit₂ F2 s2)
          rw [cast1, show (x₁ : ZMod b) - s + ((T + s : ℕ) : ZMod b) = x₁ + T by
            push_cast; ring]
          exact x2
        rw [mulEq, entry]
    rw [right, left]
  rw [terms] at I1
  have Bx : B (x₂ : ZMod b) = B x₁ := by rw [e]
  have BT : B ((x₂ : ZMod b) + T) = B ((x₁ : ZMod b) + T) := by rw [e]
  rw [Bx, BT] at I2
  linear_combination I2 - I1

/-- **`eq:cut-difference` between a placement in a wide item and one in the word**, from the
translation of the entries of larger reach and the two cuts. -/
theorem item_word_descent (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l))
    (ha : b ∣ a) (hl : (l : ZMod b) = c) (long : 2 * b + c ≤ l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (H : Translates h b c T) (bA : b ≤ A) (AN : A ≤ N - b) (bdA : b ∣ A)
    (cutA : heightB F (A - 1) = 1) (bC : b ≤ C) (CN : C ≤ N - b) (bdC : b ∣ N - C)
    (cutC : heightB F C = 1)
    (e : (x₁ : ZMod b) = x₂) (Tb : T < b) (x0 : 0 < x₁) (y0 : 0 < x₂)
    (x1 : (x₁ : ZMod b) ≠ 0) (x2 : (x₁ : ZMod b) + T ≠ c) (h0 : 0 < h₀)
    (hb : h₀ < b ∨ h₀ = b ∧ 0 < T ∧ 0 < c) (fit₁ : x₁ + h₀ + T < l) (fit₂ : x₂ + h₀ + T < N)
    (land : (x₁ : ZMod b) + h₀ ≠ 0)
    (diagonal : 0 < T ∨ heightB F h₀ ≠ 1 ∧ heightB (SkewGluing.rotate F) h₀ ≠ 1)
    (outer₁ : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l →
      b + c < l' → ¬(a' < x₁ ∧ x₁ + h₀ + T < a' + l'))
    (outer₂ : ∀ a' l', IsPositiveItem (wordX F) (wordY F) a' (a' + l') → a' + l' < N →
      b + c < l' → ¬(a' < x₂ ∧ x₂ + h₀ + T < a' + l')) :
    (B ((x₁ : ZMod b) + h₀) - B h₀)
        * ((M.coequal.board 0 (item_reach hreach M)).ent x₁ (x₁ + T : ℕ)
          - (h.board 0 hreach).ent x₂ (x₂ + T : ℕ))
      + (B ((x₁ : ZMod b) + T) + B h₀)
        * ((M.coequal.board 0 (item_reach hreach M)).ent (x₁ + h₀ : ℕ) (x₁ + h₀ + T : ℕ)
          - (h.board 0 hreach).ent (x₂ + h₀ : ℕ) (x₂ + h₀ + T : ℕ)) = 0 := by
  have b0 : 0 < b := by omega
  have hN := M.lt_top
  have root := Sub.root (hreach := hreach) L N2
  have alF : a + l < span F := h.span_left.symm ▸ hN
  have reach := item_reach hreach M
  have facts : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, W⟩ := child_lists hreach (listsAt_of_facts L cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt W cb (funext fun z => ite_eq_left rfl) L.odd hl
  have U := Offsets.commonUnits_item (g := b) (n := b) M.left h.left ν1 μ1 le_rfl
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  have item : Sub h hreach b c B M.coequal reach a :=
    { facts := facts
      two := by omega
      offset := ha
      fit := hN.le
      units := U
      arms := fun v x i vb V V' q => item_arm L cb N2 M ha hl long ν1 μ1 vb V V' q
      deriv := fun v x i t vb V V' q vt t0 tl strict =>
        deriv_reference L cb N2 least M ha hl long ν1 μ1 vb V V' q vt t0 tl strict
      opening := fun p j pj jb =>
        strip_entry L cb least M (by omega) ν1 μ1 pj.le (by omega) jb (Or.inl pj)
      closing := fun p j pj jb => by
        have q : M.turn.left.mu h.rot.left = M.left.nu h.left := by
          change uS (isConnectedSkew_rotate M.turn.left.connected)
              * (uS (isConnectedSkew_rotate h.rot.left))⁻¹ = uS M.left.connected * (uS h.left)⁻¹
          rw [uS_congr_diagram (isConnectedSkew_rotate M.turn.left.connected) M.left.connected
              (SkewGluing.rotate_rotate (D := D)),
            uS_congr_diagram (isConnectedSkew_rotate h.rot.left) h.left
              (SkewGluing.rotate_rotate (D := F))]
        exact strip_entry (h := h.rot) (hreach := reach_rot hreach) L.turned cb
          (fun p hp => least p fun z => neg_injective (hp z)) M.turn (by omega) μ1
          (fun s s0 sb => q ▸ ν1 s s0 sb) pj.le (by omega) jb (Or.inl pj)
      entries := fun p q pq ql => by
        have W : Wide F (b + c) (a + p) (a + q) a l :=
          ⟨hpos, alF, by omega, by omega, by omega⟩
        have s := itemWord_spec h.left W.1 W.2.1
        rw [domEntry_item h.left (by omega) W, show a + p - a = p by omega,
          show a + q - a = q by omega]
        exact domEntry_congr M.coequal.left s.connected M.left.span_eq s.span_eq
          (fun k hk => by
            exact ⟨(M.left.wordX_eq k hk).trans (s.wordX_eq k hk).symm,
              (M.left.wordY_eq k hk).trans (s.wordY_eq k hk).symm⟩) pq }
  refine sub_first L cb least item root H bA AN bdA cutA bC CN bdC cutC e Tb x0 y0 x1 x2 h0 hb
    fit₁ fit₂ land ?_ outer₁ outer₂
  rcases Nat.eq_zero_or_pos T with T0 | T0
  swap
  · exact Or.inl T0
  obtain ⟨d1, d2⟩ := diagonal.resolve_left (by omega)
  have hle : h₀ < b := by
    rcases hb with q | q
    · exact q
    · omega
  refine Or.inr ⟨?_, ?_⟩
  · rw [board_nat (by omega), board_nat (by omega)]
    exact strip_entry L cb least M (by omega) ν1 μ1 le_rfl hle hle.le (Or.inr d1)
  · have turned : (M.coequal.board 0 reach).ent ((l : ℤ) - h₀) ((l : ℤ) - h₀)
        = SkewExistenceAyb.ent (cM h.rot.left h.rot.span_left) h₀ (N - h₀) := by
      rw [show (l : ℤ) - h₀ = ((l - h₀ : ℕ) : ℤ) by omega, board_nat (by omega),
        show l - (l - h₀) = h₀ by omega,
        ← cM_rotate_ent M.coequal.left M.coequal.span_left M.coequal.rot.left
          M.coequal.rot.span_left]
      have q : M.turn.left.mu h.rot.left = M.left.nu h.left := by
        change uS (isConnectedSkew_rotate M.turn.left.connected)
            * (uS (isConnectedSkew_rotate h.rot.left))⁻¹ = uS M.left.connected * (uS h.left)⁻¹
        rw [uS_congr_diagram (isConnectedSkew_rotate M.turn.left.connected) M.left.connected
            (SkewGluing.rotate_rotate (D := D)),
          uS_congr_diagram (isConnectedSkew_rotate h.rot.left) h.left
            (SkewGluing.rotate_rotate (D := F))]
      exact strip_entry (h := h.rot) (hreach := reach_rot hreach) L.turned cb
        (fun p hp => least p fun z => neg_injective (hp z)) M.turn (by omega) μ1
        (fun s s0 sb => q ▸ ν1 s s0 sb) le_rfl hle hle.le (Or.inr d2)
    have word : (h.board 0 hreach).ent ((N : ℤ) - h₀) ((N : ℤ) - h₀)
        = SkewExistenceAyb.ent (cM h.rot.left h.rot.span_left) h₀ (N - h₀) := by
      have NN : h₀ ≤ N := by omega
      rw [show (N : ℤ) - h₀ = ((N - h₀ : ℕ) : ℤ) by omega, board_nat (by omega),
        show N - (N - h₀) = h₀ by omega,
        ← cM_rotate_ent h.left h.span_left h.rot.left h.rot.span_left]
    rw [turned, word]

/-- **`eq:cut-difference`, first identity, for the smallest-domain entries**: at every private
  start,
for `0 < T < b`. -/
theorem cut_first (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (H : Translates h b c T) (bA : b ≤ A) (AN : A ≤ N - b)
    (bdA : b ∣ A) (cutA : heightB F (A - 1) = 1) (bC : b ≤ C) (CN : C ≤ N - b)
    (bdC : b ∣ N - C) (cutC : heightB F C = 1)
    (e : (y₁ : ZMod b) = y₂) (T0 : 0 < T) (Tb : T < b) (y1 : (y₁ : ZMod b) ≠ 0)
    (y2 : (y₁ : ZMod b) + T ≠ c) (h0 : 0 < h₀) (hb : h₀ < b ∨ h₀ = b ∧ 0 < c)
    (fit₁ : y₁ + h₀ + T < N) (fit₂ : y₂ + h₀ + T < N) (land : (y₁ : ZMod b) + h₀ ≠ 0) :
    (B ((y₁ : ZMod b) + h₀) - B h₀)
        * (domEntry (b + c) F h.left y₁ (y₁ + T) - domEntry (b + c) F h.left y₂ (y₂ + T))
      + (B ((y₁ : ZMod b) + T) + B h₀)
        * (domEntry (b + c) F h.left (y₁ + h₀) (y₁ + h₀ + T)
          - domEntry (b + c) F h.left (y₂ + h₀) (y₂ + h₀ + T)) = 0 := by
  have b0 : 0 < b := by omega
  have hle : h₀ ≤ b := by
    rcases hb with d | d
    exacts [d.le, d.1.le]
  have root := Sub.root (hreach := hreach) L N2
  have pos : ∀ p : ℕ, (p : ZMod b) ≠ 0 → 0 < p := fun p ne =>
    Nat.pos_of_ne_zero fun z => ne (by rw [z, Nat.cast_zero])
  -- a domain for each start, with the word's entries in its terms
  have place : ∀ y : ℕ, (y : ZMod b) = y₁ → y + h₀ + T < N →
      ∃ (X X' : Diagram) (l : ℕ) (k : Coequal X X' l)
        (kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0) (o x : ℕ),
        Sub h hreach b c B k kr o ∧ o + x = y ∧ (x : ZMod b) = y₁ ∧ x + h₀ + T < l ∧
          (∀ a' l', IsPositiveItem (wordX X) (wordY X) a' (a' + l') → a' + l' < l →
            b + c < l' → ¬(a' < x ∧ x + h₀ + T < a' + l')) ∧
          (k.board 0 kr).ent x (x + T : ℕ) = domEntry (b + c) F h.left y (y + T) ∧
          ((y₁ : ZMod b) + h₀ + T ≠ c →
            (k.board 0 kr).ent (x + h₀ : ℕ) (x + h₀ + T : ℕ)
              = domEntry (b + c) F h.left (y + h₀) (y + h₀ + T)) := by
    intro y ey fit
    obtain ⟨X, X', l, k, kr, o, x, S, e1, e2, e3, e4⟩ :=
      root.exists_inner (x := y) (m := h₀ + T) cb least (by omega)
    have ex : (x : ZMod b) = y₁ := e2.trans ey
    have outer : ∀ a' l', IsPositiveItem (wordX X) (wordY X) a' (a' + l') → a' + l' < l →
        b + c < l' → ¬(a' < x ∧ x + h₀ + T < a' + l') := fun a' l' p q w c' =>
      e4 a' l' p q w ⟨c'.1, by omega⟩
    have eo : o + x = y := by omega
    have N' := S.two
    have canon := moving_entries (h := k) (hreach := kr) (x := x) (h₀ := h₀) (T := T) S.facts cb
      (by omega) least hle outer
    have x1 : (x : ZMod b) ≠ 0 := by rwa [ex]
    have x2 : (x : ZMod b) + T ≠ c := by rwa [ex]
    refine ⟨X, X', l, k, kr, o, x, S, eo, ex, by omega, outer, ?_, fun q => ?_⟩
    · rw [board_nat (by omega), canon.1 x le_rfl (by omega) x1 x2,
        S.entries _ _ (by omega) (by omega), eo, show o + (x + T) = y + T by omega]
    · have lx : (x : ZMod b) + h₀ ≠ 0 := by rwa [ex]
      have j1 : ((x + h₀ + T : ℕ) : ZMod b) ≠ c := by
        simpa only [Nat.cast_add, ex] using q
      rw [board_nat (by omega), canon.2 (x + h₀ + T) (by omega) le_rfl lx j1,
        S.entries _ _ (by omega) (by omega), show o + (x + h₀) = y + h₀ by omega,
        show o + (x + h₀ + T) = y + h₀ + T by omega]
  obtain ⟨X, X', l, k, kr, o, x, S, -, ex, f, out, v1, v2⟩ := place y₁ rfl fit₁
  obtain ⟨Z, Z', m, q, qr, p, z, S', -, ez, f', out', w1, w2⟩ := place y₂ e.symm fit₂
  have main := sub_first (x₁ := x) (x₂ := z) L cb least S S' H bA AN bdA cutA bC CN bdC cutC
    (by rw [ex, ez]) Tb (pos x (by rwa [ex])) (pos z (by rwa [ez])) (by rwa [ex])
    (by rwa [ex]) h0 (by
      rcases hb with d | d
      · exact Or.inl d
      · exact Or.inr ⟨d.1, T0, d.2⟩) f f' (by rwa [ex]) (Or.inl T0) out out'
  rw [ex, v1, w1] at main
  by_cases mix : (y₁ : ZMod b) + h₀ + T = c
  · have z : B ((y₁ : ZMod b) + T) + B h₀ = 0 := by
      have q' : (y₁ : ZMod b) + T = c - h₀ := by linear_combination mix
      rw [q', L.odd, neg_add_cancel]
    rw [z, zero_mul, add_zero] at main ⊢
    exact main
  rwa [v2 mix, w2 mix] at main

/-- **`eq:cut-difference`, second identity, for the smallest-domain entries**, `0 < T < b`. -/
theorem cut_second (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (H : Translates h b c T) (bA : b ≤ A) (AN : A ≤ N - b)
    (bdA : b ∣ A) (cutA : heightB F (A - 1) = 1) (bC : b ≤ C) (CN : C ≤ N - b)
    (bdC : b ∣ N - C) (cutC : heightB F C = 1) (e : (y₁ : ZMod b) = y₂) (T0 : 0 < T)
    (Tb : T < b) (y1 : (y₁ : ZMod b) ≠ 0) (y2 : (y₁ : ZMod b) + T ≠ c) (fit₁ : y₁ + T < N)
    (fit₂ : y₂ + T < N) :
    (B y₁ + B ((y₁ : ZMod b) + T))
      * (domEntry (b + c) F h.left y₁ (y₁ + T) - domEntry (b + c) F h.left y₂ (y₂ + T)) = 0 := by
  have b0 : 0 < b := by omega
  have root := Sub.root (hreach := hreach) L N2
  have place : ∀ y : ℕ, (y : ZMod b) = y₁ → y + T < N →
      ∃ (X X' : Diagram) (l : ℕ) (k : Coequal X X' l)
        (kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0) (o x : ℕ),
        Sub h hreach b c B k kr o ∧ (x : ZMod b) = y₁ ∧ x + T < l ∧
          (∀ a' l', IsPositiveItem (wordX X) (wordY X) a' (a' + l') → a' + l' < l →
            b + c < l' → ¬(a' < x ∧ x + T < a' + l')) ∧
          (k.board 0 kr).ent x (x + T : ℕ) = domEntry (b + c) F h.left y (y + T) := by
    intro y ey fit
    obtain ⟨X, X', l, k, kr, o, x, S, e1, e2, e3, e4⟩ :=
      root.exists_inner (x := y) (m := T) cb least (by omega)
    have ex : (x : ZMod b) = y₁ := e2.trans ey
    have eo : o + x = y := by omega
    refine ⟨X, X', l, k, kr, o, x, S, ex, e3, e4, ?_⟩
    rw [board_nat (by omega),
      ← kernel_eq_dom_of_covers (h := k) (hreach := kr) S.facts cb least (x := x) (T := T)
        (by rwa [ex]) (by rwa [ex]) e4 le_rfl le_rfl,
      S.entries _ _ (by omega) (by omega), eo, show o + (x + T) = y + T by omega]
  obtain ⟨X, X', l, k, kr, o, x, S, ex, f, out, v⟩ := place y₁ rfl fit₁
  obtain ⟨Z, Z', m, q, qr, p, z, S', ez, f', out', w⟩ := place y₂ e.symm fit₂
  have main := sub_second (x₁ := x) (x₂ := z) L cb least S S' H bA AN bdA cutA bC CN bdC cutC
    (by rw [ex, ez]) Tb (by rwa [ex]) (by rwa [ex]) f f' out out'
  rwa [ex, v, w] at main

end SkewExistenceAyb.CutDomains
