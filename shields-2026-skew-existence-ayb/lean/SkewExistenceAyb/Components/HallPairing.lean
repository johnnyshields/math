/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.SpechtIso

/-!
# The Hall pairing, Young modules and ribbon probes

The second half of `prop:partition-probes`.  The pairing `hall D E` is the one making the
straight skew Schur functions orthonormal.  It is the dimension of the space of equivariant maps
between the skew Specht modules; the line diagram of a composition (disjoint rows) has skew Schur
function `h_γ`, and `⟨h_γ, s_D⟩ = K_{D,γ}`, which is the defining property of the Hall pairing.
The pairing with the ribbon of a cut set `S` is the exact descent count `d_D(S)`, and the `p(n)`
partition probes are minimal in number among linear probes.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing Equiv
open scoped MonoidAlgebra

variable {K : Type*} [Field K] {n : ℕ} {D E : Diagram}

/-! ### The pairing -/

/-- **The Hall pairing** of two skew Schur functions of degree `n`: the straight skew Schur
functions are orthonormal. -/
noncomputable def hall (n : ℕ) (D E : Diagram) : ℤ :=
  ∑ ν : n.Partition, lrCoeff D n ν * lrCoeff E n ν

instance (D : Diagram) (n : ℕ) : SMulCommClass K[Perm (Fin n)] K (SpechtMod K D n) :=
  ⟨fun r c x => (spechtEquiv K D n).injective (by
    rw [spechtEquiv_smul, map_smul (spechtEquiv K D n), map_smul, map_smul (spechtEquiv K D n),
      spechtEquiv_smul])⟩

section Hom

variable {G : Type*} [Ring G] {M N : Type*} [AddCommGroup M] [Module G M] [AddCommGroup N]
  [Module G N] [Module K N] [SMulCommClass G K N] [Module K M] [Algebra K G]
  [IsScalarTower K G M] [IsScalarTower K G N]

/-- Equivariant maps of finite-dimensional modules form a finite-dimensional space. -/
theorem finiteDimensional_hom [FiniteDimensional K M] [FiniteDimensional K N] :
    FiniteDimensional K (M →ₗ[G] N) :=
  FiniteDimensional.of_injective (LinearMap.restrictScalarsₗ K G M N K)
    (LinearMap.restrictScalars_injective K)

/-- Maps into a product. -/
def homPiEquiv {ι : Type*} (B : ι → Type*) [∀ i, AddCommGroup (B i)] [∀ i, Module G (B i)]
    [∀ i, Module K (B i)] [∀ i, SMulCommClass G K (B i)] :
    (M →ₗ[G] ∀ i, B i) ≃ₗ[K] ∀ i, M →ₗ[G] B i where
  toFun φ i := LinearMap.proj i ∘ₗ φ
  invFun f := LinearMap.pi f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Hom

variable (K) in
/-- The space of equivariant maps between two straight modules has dimension one or zero. -/
theorem finrank_hom_straight (hK : (n.factorial : K) ≠ 0) (ν μ : n.Partition) :
    Module.finrank K
        (SpechtMod K (straight ν) n →ₗ[K[Perm (Fin n)]] SpechtMod K (straight μ) n)
      = if ν = μ then 1 else 0 := by
  have := isSimpleModule_straight hK ν
  have := isSimpleModule_straight hK μ
  split_ifs with h
  · subst h
    have := nontrivial_spechtMod (K := K) (isSkew_straight ν) (card_straight ν) hK
    refine finrank_eq_one (LinearMap.id : SpechtMod K (straight ν) n →ₗ[K[Perm (Fin n)]] _)
      (fun h => ?_) fun φ => ?_
    · obtain ⟨x, hx⟩ := exists_ne (0 : SpechtMod K (straight ν) n)
      exact hx (LinearMap.congr_fun h x)
    · obtain ⟨c, hc⟩ := end_straight_scalar hK ν φ
      exact ⟨c, LinearMap.ext fun x => (hc x).symm⟩
  · have : Subsingleton
        (SpechtMod K (straight ν) n →ₗ[K[Perm (Fin n)]] SpechtMod K (straight μ) n) :=
      ⟨fun a b => by
        have e : IsEmpty
            (SpechtMod K (straight ν) n ≃ₗ[K[Perm (Fin n)]] SpechtMod K (straight μ) n) :=
          ⟨fun e => h (straight_injective hK e)⟩
        rw [eq_zero_of_not_equiv e a, eq_zero_of_not_equiv e b]⟩
    exact Module.finrank_zero_of_subsingleton

variable (K) in
/-- Maps between two sums of straight modules. -/
theorem finrank_hom_sum (hK : (n.factorial : K) ≠ 0) (a b : n.Partition → ℕ) :
    Module.finrank K
        ((∀ j : Σ ν : n.Partition, Fin (a ν), SpechtMod K (straight j.1) n)
          →ₗ[K[Perm (Fin n)]]
            ∀ j : Σ ν : n.Partition, Fin (b ν), SpechtMod K (straight j.1) n)
      = ∑ ν, a ν * b ν := by
  classical
  have fin : ∀ ν μ : n.Partition, FiniteDimensional K
      (SpechtMod K (straight ν) n →ₗ[K[Perm (Fin n)]] SpechtMod K (straight μ) n) :=
    fun _ _ => finiteDimensional_hom
  have e2 := (LinearMap.lsum K[Perm (Fin n)]
    (fun i : Σ ν : n.Partition, Fin (a ν) => SpechtMod K (straight i.1) n) K
    (M := ∀ j : Σ ν : n.Partition, Fin (b ν), SpechtMod K (straight j.1) n)).symm
  have e3 : (∀ i : Σ ν : n.Partition, Fin (a ν), SpechtMod K (straight i.1) n
        →ₗ[K[Perm (Fin n)]]
          ∀ j : Σ ν : n.Partition, Fin (b ν), SpechtMod K (straight j.1) n)
      ≃ₗ[K] (∀ i : Σ ν : n.Partition, Fin (a ν), ∀ j : Σ ν : n.Partition, Fin (b ν),
        SpechtMod K (straight i.1) n →ₗ[K[Perm (Fin n)]] SpechtMod K (straight j.1) n) :=
    LinearEquiv.piCongrRight fun i => homPiEquiv _
  rw [(e2.trans e3).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, finrank_hom_straight K hK]
  have count : ∀ ν : n.Partition,
      ∑ j : Σ μ : n.Partition, Fin (b μ), (if ν = j.1 then (1 : ℕ) else 0) = b ν := by
    intro ν
    rw [Fintype.sum_sigma, sum_eq_single ν]
    · simp
    · intro μ _ h
      simp [h.symm]
    · exact fun h => absurd (mem_univ _) h
  simp only [count]
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **The pairing is the dimension of the space of equivariant maps.** -/
theorem hall_eq_finrank_hom (hD : IsSkew D) (hE : IsSkew E) (hn : D.card = n) (hm : E.card = n)
    (hK : (n.factorial : K) ≠ 0) :
    hall n D E
      = Module.finrank K (SpechtMod K D n →ₗ[K[Perm (Fin n)]] SpechtMod K E n) := by
  obtain ⟨pD, ⟨eD⟩⟩ := spechtMod_equiv_sum_straight hD hn hK
  obtain ⟨pE, ⟨eE⟩⟩ := spechtMod_equiv_sum_straight hE hm hK
  have e1 : (SpechtMod K D n →ₗ[K[Perm (Fin n)]] SpechtMod K E n)
      ≃ₗ[K] ((∀ j : Σ ν : n.Partition, Fin (lrCoeff D n ν).toNat, SpechtMod K (straight j.1) n)
        →ₗ[K[Perm (Fin n)]]
          ∀ j : Σ ν : n.Partition, Fin (lrCoeff E n ν).toNat, SpechtMod K (straight j.1) n) :=
    { toFun := fun φ => eE.toLinearMap ∘ₗ φ ∘ₗ eD.symm.toLinearMap
      invFun := fun ψ => eE.symm.toLinearMap ∘ₗ ψ ∘ₗ eD.toLinearMap
      map_add' := fun a b => by
        ext x
        simp
      map_smul' := fun c a => by
        refine LinearMap.ext fun x => ?_
        exact LinearMap.map_smul_of_tower eE.toLinearMap c _
      left_inv := fun φ => by
        ext x
        simp
      right_inv := fun ψ => by
        ext x
        simp }
  rw [e1.finrank_eq, finrank_hom_sum K hK]
  unfold hall
  push_cast
  exact sum_congr rfl fun ν _ => by
    rw [Int.toNat_of_nonneg (pD ν), Int.toNat_of_nonneg (pE ν)]

/-! ### Line diagrams and ribbons -/

/-- The number of cuts at or before the label `l`: the block of `l`. -/
def rk (S : Finset ℕ) (l : ℕ) : ℕ := #{s ∈ S | s ≤ l}

theorem rk_mono (S : Finset ℕ) : Monotone (rk S) := fun _ _ h =>
  card_le_card fun s hs => by
    rw [mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.trans h⟩

theorem rk_succ (S : Finset ℕ) (l : ℕ) : rk S (l + 1) = rk S l + if l + 1 ∈ S then 1 else 0 := by
  unfold rk
  split_ifs with h
  · have : {s ∈ S | s ≤ l + 1} = insert (l + 1) {s ∈ S | s ≤ l} := by
      ext s
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hs, hle⟩
        rcases eq_or_lt_of_le hle with h | h
        · exact .inl h
        · exact .inr ⟨hs, by omega⟩
      · rintro (rfl | ⟨hs, hle⟩)
        · exact ⟨h, le_rfl⟩
        · exact ⟨hs, by omega⟩
    rw [this, card_insert_of_notMem (by simp)]
  · rw [add_zero]
    congr 1
    refine filter_congr fun s hs => ⟨fun hle => ?_, fun hle => by omega⟩
    rcases eq_or_lt_of_le hle with h' | h'
    · exact absurd (h' ▸ hs) h
    · omega

theorem rk_add_le (S : Finset ℕ) (a k : ℕ) : rk S (a + k) ≤ rk S a + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, rk_succ]
    split_ifs <;> omega

theorem rk_le_self {S : Finset ℕ} {m : ℕ} (hS : S ⊆ Ico 1 m) (l : ℕ) : rk S l ≤ l := by
  have h0 : rk S 0 = 0 := by
    unfold rk
    rw [card_eq_zero, filter_eq_empty_iff]
    intro s hs
    have := (mem_Ico.1 (hS hs)).1
    omega
  have := rk_add_le S 0 l
  rw [zero_add] at this
  omega

/-- The line diagram of a cut set: disjoint rows, the block of `l` in row `-rk l`. -/
def linePos (S : Finset ℕ) (l : Fin n) : ℤ × ℤ := (-(rk S l : ℤ), (l : ℕ))

/-- The ribbon of a cut set: consecutive blocks overlap in one column. -/
def ribbonPos (S : Finset ℕ) (l : Fin n) : ℤ × ℤ := (-(rk S l : ℤ), ((l : ℕ) : ℤ) - rk S l)

/-- Disjoint rows with the block sizes of `S`. -/
def lineDiagram (n : ℕ) (S : Finset ℕ) : Diagram := univ.image (linePos (n := n) S)

/-- The ribbon with the block sizes of `S`, listed from the bottom row. -/
def ribbonDiagram (n : ℕ) (S : Finset ℕ) : Diagram := univ.image (ribbonPos (n := n) S)

theorem linePos_injective (S : Finset ℕ) : Function.Injective (linePos (n := n) S) := by
  intro a b h
  exact Fin.ext (by simpa [linePos] using (Prod.ext_iff.1 h).2)

theorem ribbonPos_injective (S : Finset ℕ) : Function.Injective (ribbonPos (n := n) S) := by
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [ribbonPos, neg_inj, Nat.cast_inj] at h1 h2
  exact Fin.ext (by omega)

theorem card_lineDiagram (S : Finset ℕ) : (lineDiagram n S).card = n := by
  rw [lineDiagram, card_image_of_injective _ (linePos_injective S), card_univ, Fintype.card_fin]

theorem card_ribbonDiagram (S : Finset ℕ) : (ribbonDiagram n S).card = n := by
  rw [ribbonDiagram, card_image_of_injective _ (ribbonPos_injective S), card_univ,
    Fintype.card_fin]

theorem isSkew_lineDiagram (S : Finset ℕ) : IsSkew (lineDiagram n S) := by
  intro x hx y hy h1 h2 i hi j hj
  obtain ⟨a, -, rfl⟩ := mem_image.1 hx
  obtain ⟨b, -, rfl⟩ := mem_image.1 hy
  simp only [linePos, mem_Icc] at h1 h2 hi hj
  have hab : (a : ℕ) ≤ b := by exact_mod_cast h2
  have := rk_mono S hab
  have hj0 : 0 ≤ j := le_trans (Int.natCast_nonneg _) hj.1
  have hjn : j.toNat < n := by
    have := b.2
    omega
  have h3 := rk_mono S (show (a : ℕ) ≤ j.toNat by omega)
  have h4 := rk_mono S (show j.toNat ≤ (b : ℕ) by omega)
  refine mem_image.2 ⟨⟨j.toNat, hjn⟩, mem_univ _, Prod.ext ?_ ?_⟩
  · simp only [linePos]
    omega
  · simp only [linePos]
    omega

theorem isSkew_ribbonDiagram {S : Finset ℕ} (hS : S ⊆ Ico 1 n) : IsSkew (ribbonDiagram n S) := by
  intro x hx y hy h1 h2 i hi j hj
  obtain ⟨a, -, rfl⟩ := mem_image.1 hx
  obtain ⟨b, -, rfl⟩ := mem_image.1 hy
  simp only [ribbonPos, mem_Icc] at h1 h2 hi hj
  have ha := rk_le_self hS a
  have hb := rk_le_self hS b
  have hr : rk S b ≤ rk S a := by omega
  by_cases he : rk S a = rk S b
  · have hab : (a : ℕ) ≤ b := by omega
    set l := (j + rk S a).toNat with hl
    have hal : (a : ℕ) ≤ l := by omega
    have hlb : l ≤ b := by omega
    have h3 := rk_mono S hal
    have h4 := rk_mono S hlb
    refine mem_image.2 ⟨⟨l, hlb.trans_lt b.2⟩, mem_univ _, Prod.ext ?_ ?_⟩
    · simp only [ribbonPos]
      omega
    · simp only [ribbonPos]
      omega
  · have hba : (b : ℕ) ≤ a := by
      by_contra h
      have := rk_mono S (show (a : ℕ) ≤ b by omega)
      omega
    have hstep := rk_add_le S b (a - b)
    rw [Nat.add_sub_cancel' hba] at hstep
    -- the two cells lie in one column
    set k := (-i).toNat with hk
    set l := (b : ℕ) + (k - rk S b) with hl
    have hkr : rk S b ≤ k ∧ k ≤ rk S a := by omega
    have hla : l ≤ a := by omega
    have h3 := rk_add_le S b (k - rk S b)
    have h4 := rk_add_le S l (a - l)
    rw [Nat.add_sub_cancel' hla] at h4
    rw [← hl] at h3
    refine mem_image.2 ⟨⟨l, hla.trans_lt a.2⟩, mem_univ _, Prod.ext ?_ ?_⟩
    · simp only [ribbonPos]
      omega
    · simp only [ribbonPos]
      omega

/-! ### Words -/

/-- The number of positions carrying the letter `i`. -/
def content' {m : ℕ} (w : Fin n → Fin m) (i : Fin m) : ℕ := #{l | w l = i}

/-- The descent set of a word: the positions `i` with `w i < w (i - 1)`. -/
def desWord {m : ℕ} (w : Fin n → Fin m) : Finset ℕ :=
  {i ∈ Ico 1 n | ∃ a b : Fin n, (a : ℕ) + 1 = i ∧ (b : ℕ) = i ∧ w b < w a}

theorem mem_desWord {m : ℕ} {w : Fin n → Fin m} {a b : Fin n} (h : (a : ℕ) + 1 = b) :
    (b : ℕ) ∈ desWord w ↔ w b < w a := by
  rw [desWord, mem_filter, mem_Ico]
  constructor
  · rintro ⟨-, a', b', ha, hb, hlt⟩
    have e1 : a' = a := Fin.ext (by omega)
    have e2 : b' = b := Fin.ext hb
    rwa [e1, e2] at hlt
  · exact fun hlt => ⟨⟨by omega, b.2⟩, a, b, h, rfl, hlt⟩

/-- Weak increase inside a block. -/
theorem le_of_rk_eq {m : ℕ} {S : Finset ℕ} {w : Fin n → Fin m} (hw : desWord w ⊆ S) {a b : Fin n}
    (hab : (a : ℕ) ≤ b) (h : rk S a = rk S b) : w a ≤ w b := by
  suffices H : ∀ k (b : Fin n), (b : ℕ) = a + k → rk S b = rk S a → w a ≤ w b from
    H (b - a) b (by omega) h.symm
  intro k
  induction k with
  | zero =>
    intro b hb _
    rw [Fin.ext (show (b : ℕ) = a by omega)]
  | succ k ih =>
    intro b hb hr
    set c : Fin n := ⟨a + k, by have := b.2; omega⟩ with hc
    have h1 := rk_mono S (show (a : ℕ) ≤ c by simp [hc])
    have h2 := rk_succ S c
    have h3 : (c : ℕ) + 1 = b := by simp [hc]; omega
    rw [h3] at h2
    have hbS : (b : ℕ) ∉ S := by
      intro hmem
      rw [ite_eq_left hmem] at h2
      omega
    rw [ite_eq_right hbS] at h2
    refine (ih c (by simp [hc]) (by omega)).trans (not_lt.1 fun hlt => hbS ?_)
    exact hw ((mem_desWord h3).2 hlt)

/-- A filling of a diagram parametrized by labels is a word. -/
noncomputable def wordEquiv {pos : Fin n → ℤ × ℤ} (hpos : Function.Injective pos) :
    Fin n ≃ (univ.image pos : Diagram) :=
  Equiv.ofBijective (fun l => ⟨pos l, mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun a b h => hpos (congrArg Subtype.val h), fun x => by
      obtain ⟨l, -, hl⟩ := mem_image.1 x.2
      exact ⟨l, Subtype.ext hl⟩⟩

theorem kostka_eq_card_words {m : ℕ} {pos : Fin n → ℤ × ℤ} (hpos : Function.Injective pos)
    (δ : Fin m → ℕ) (P : (Fin n → Fin m) → Prop)
    (h : ∀ T : ↥(univ.image pos : Diagram) → Fin m,
      IsSemistandard _ (fun x => (T x : ℕ)) ↔ P (T ∘ wordEquiv hpos)) :
    kostka (univ.image pos) δ = Nat.card {w : Fin n → Fin m // P w ∧ ∀ i, content' w i = δ i} := by
  have cont : ∀ (T : ↥(univ.image pos : Diagram) → Fin m) i,
      content T i = content' (T ∘ wordEquiv hpos) i := by
    intro T i
    refine (card_bij (fun l _ => wordEquiv hpos l) (fun l hl => ?_)
      (fun a _ b _ e => (wordEquiv hpos).injective e) fun x hx => ?_).symm
    · simpa [content'] using hl
    · exact ⟨(wordEquiv hpos).symm x, by simpa [content'] using hx, by simp⟩
  refine Nat.card_congr
    { toFun := fun T => ⟨T.1.1 ∘ wordEquiv hpos, (h _).1 T.1.2,
        fun i => (cont _ i).symm.trans (T.2 i)⟩
      invFun := fun w => ⟨⟨w.1 ∘ (wordEquiv hpos).symm, (h _).2 (by
          convert w.2.1
          funext l
          simp)⟩, fun i => by
        rw [cont]
        refine Eq.trans ?_ (w.2.2 i)
        congr 1
        funext l
        simp⟩
      left_inv := fun T => Subtype.ext (Subtype.ext (funext fun x => by simp))
      right_inv := fun w => Subtype.ext (funext fun l => by simp) }

/-! ### Fillings of line diagrams and ribbons -/

theorem semistandard_line_iff {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Ico 1 n)
    (T : lineDiagram n S → Fin m) :
    IsSemistandard _ (fun x => (T x : ℕ))
      ↔ desWord (T ∘ wordEquiv (linePos_injective S)) ⊆ S := by
  set e := wordEquiv (linePos_injective (n := n) S) with he
  have pos : ∀ l, (e l).1 = linePos S l := fun _ => rfl
  constructor
  · intro h i hi
    obtain ⟨hI, a, b, ha, hb, hlt⟩ := mem_filter.1 hi
    by_contra hiS
    have hr : rk S b = rk S a := by
      have := rk_succ S a
      rw [show (a : ℕ) + 1 = b by omega, ite_eq_right (hb ▸ hiS)] at this
      simpa using this
    have := (h (e a) (e b) (by rw [pos, pos]; simp [linePos, hr])
      (by rw [pos, pos]; simp [linePos]; omega)).1
    exact absurd (Fin.lt_def.1 hlt) (not_lt.2 this)
  · intro h x y h1 h2
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [pos, pos] at h1 h2 ⊢
    simp only [linePos, neg_le_neg_iff, Nat.cast_le] at h1 h2
    have hr : rk S a = rk S b := le_antisymm (rk_mono S h2) h1
    refine ⟨Fin.le_def.1 (le_of_rk_eq h h2 hr), fun hc hrow => ?_⟩
    simp only [linePos, Nat.cast_inj] at hc hrow
    have : a = b := Fin.ext hc
    subst this
    exact absurd hrow (lt_irrefl _)

theorem semistandard_ribbon_iff {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Ico 1 n)
    (T : ribbonDiagram n S → Fin m) :
    IsSemistandard _ (fun x => (T x : ℕ))
      ↔ desWord (T ∘ wordEquiv (ribbonPos_injective S)) = S := by
  set e := wordEquiv (ribbonPos_injective (n := n) S) with he
  have pos : ∀ l, (e l).1 = ribbonPos S l := fun _ => rfl
  set w := T ∘ e with hw
  constructor
  · intro h
    refine Finset.Subset.antisymm (fun i hi => ?_) fun i hi => ?_
    · obtain ⟨hI, a, b, ha, hb, hlt⟩ := mem_filter.1 hi
      by_contra hiS
      have hr : rk S b = rk S a := by
        have := rk_succ S a
        rw [show (a : ℕ) + 1 = b by omega, ite_eq_right (hb ▸ hiS)] at this
        simpa using this
      have := (h (e a) (e b) (by rw [pos, pos]; simp [ribbonPos, hr])
        (by rw [pos, pos]; simp [ribbonPos, hr]; omega)).1
      exact absurd (Fin.lt_def.1 hlt) (not_lt.2 this)
    · have hI := mem_Ico.1 (hS hi)
      set a : Fin n := ⟨i - 1, by omega⟩ with ha
      set b : Fin n := ⟨i, hI.2⟩ with hb
      have hab : (a : ℕ) + 1 = b := by simp [ha, hb]; omega
      have hr : rk S b = rk S a + 1 := by
        have := rk_succ S a
        rwa [hab, ite_eq_left (show (b : ℕ) ∈ S from hi)] at this
      refine (mem_desWord (w := w) hab).2 ?_
      have h1 : (ribbonPos S b).1 < (ribbonPos S a).1 := by simp [ribbonPos, hr]
      have h2 : (ribbonPos S b).2 = (ribbonPos S a).2 := by
        simp only [ribbonPos, hr]
        push_cast
        omega
      exact Fin.lt_def.2 ((h (e b) (e a) (by rw [pos, pos]; exact h1.le)
        (by rw [pos, pos]; exact h2.le)).2 (by rw [pos, pos]; exact h2)
          (by rw [pos, pos]; exact h1))
  · intro h x y h1 h2
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [pos, pos] at h1 h2 ⊢
    simp only [ribbonPos, neg_le_neg_iff, Nat.cast_le] at h1 h2
    have ha := rk_le_self hS a
    have hb := rk_le_self hS b
    change (w a : ℕ) ≤ w b ∧ (_ → _ → (w a : ℕ) < w b)
    by_cases he' : rk S a = rk S b
    · have hab : (a : ℕ) ≤ b := by omega
      refine ⟨Fin.le_def.1 (le_of_rk_eq h.subset hab he'), fun hc hrow => ?_⟩
      simp only [ribbonPos, he'] at hrow
      exact absurd hrow (lt_irrefl _)
    · have hba : (b : ℕ) < a := by
        by_contra hc
        have := rk_mono S (show (a : ℕ) ≤ b by omega)
        omega
      have step := rk_add_le S b (a - b)
      rw [Nat.add_sub_cancel' hba.le] at step
      -- every step from `b` to `a` is a cut, so the word strictly decreases
      have chain : ∀ k (c : Fin n), (c : ℕ) = b + k → (c : ℕ) ≤ a → 0 < k → w c < w b := by
        intro k
        induction k with
        | zero => omega
        | succ k ih =>
          intro c hc hca _
          set d : Fin n := ⟨b + k, by have := c.2; omega⟩ with hd
          have hdc : (d : ℕ) + 1 = c := by simp [hd]; omega
          have h3 := rk_add_le S b k
          have h4 := rk_add_le S c (a - c)
          rw [Nat.add_sub_cancel' hca] at h4
          have h5 := rk_succ S d
          rw [hdc] at h5
          have hd' : rk S d = rk S (b + k) := rfl
          have hmem : (c : ℕ) ∈ S := by
            by_contra hn'
            rw [ite_eq_right hn'] at h5
            omega
          have h6 : w c < w d := (mem_desWord hdc).1 (h ▸ hmem)
          rcases Nat.eq_zero_or_pos k with hk | hk
          · have : d = b := Fin.ext (by simp [hd, hk])
            rwa [this] at h6
          · exact h6.trans (ih d (by simp [hd]) (by simp [hd]; omega) hk)
      have := Fin.lt_def.1 (chain (a - b) a (by omega) le_rfl (by omega))
      exact ⟨this.le, fun _ _ => this⟩

end SkewExistenceAyb.Components
