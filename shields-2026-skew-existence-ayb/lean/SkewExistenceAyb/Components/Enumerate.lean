/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Evaluation

/-!
# Counting standard tableaux by a descent statistic

A layered count of the standard tableaux of a diagram according to an additive statistic of
their descents, proved equal to the count over `SYT D`, so that exact tableau numbers of
`subsec:coarse-descent` are checked by evaluation.  The algorithm adds the cells in the order
of the labels and merges the states with the same remaining cells and last row.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

/-- A cell. -/
abbrev Cell : Type := ℤ × ℤ

/-- The cells of `R` with no other cell of `R` weakly northwest. -/
def minimalCells (R : List Cell) : List Cell :=
  R.filter fun x => R.all fun y => decide (y.1 ≤ x.1 → y.2 ≤ x.2 → y = x)

/-- The linear extensions of the componentwise order, as lists in label order. -/
def extensions : ℕ → List Cell → List (List Cell)
  | 0, _ => [[]]
  | k + 1, R => (minimalCells R).flatMap fun x => (extensions k (R.erase x)).map (x :: ·)

/-- The statistic of a list continuing from the label `i` after a cell in row `last`: the sum of
`w j b` over its labels `j`, `b` recording a descent. -/
def stat (w : ℕ → Bool → ℕ) : ℕ → Option ℤ → List Cell → ℕ
  | _, _, [] => 0
  | i, last, x :: l =>
    (match last with
      | none => 0
      | some r => w i (decide (r < x.1))) + stat w (i + 1) (some x.1) l

/-! ### Distributions -/

/-- Pointwise addition of coefficient lists. -/
def addPoly : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addPoly p q

theorem getD_addPoly (p q : List ℕ) (m : ℕ) :
    (addPoly p q).getD m 0 = p.getD m 0 + q.getD m 0 := by
  induction p generalizing q m with
  | nil => simp [addPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly]
    | cons b q =>
      cases m with
      | zero => simp [addPoly]
      | succ m => simpa [addPoly] using ih q m

/-- Multiplication by `z ^ s`. -/
def shiftPoly (s : ℕ) (p : List ℕ) : List ℕ := List.replicate s 0 ++ p

theorem getD_shiftPoly (s : ℕ) (p : List ℕ) (m : ℕ) :
    (shiftPoly s p).getD m 0 = if s ≤ m then p.getD (m - s) 0 else 0 := by
  unfold shiftPoly
  split_ifs with h
  · rw [List.getD_append_right _ _ _ _ (by simpa using h), List.length_replicate]
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_replicate]

/-- A state: the remaining cells and the row of the last cell. -/
abbrev State : Type := List Cell × Option ℤ

/-- Add a distribution to a layer. -/
def insertState (s : State) (p : List ℕ) : List (State × List ℕ) → List (State × List ℕ)
  | [] => [(s, p)]
  | (t, q) :: L => if s = t then (t, addPoly p q) :: L else (t, q) :: insertState s p L

/-- Merge equal states. -/
def mergeLayer (L : List (State × List ℕ)) : List (State × List ℕ) :=
  L.foldr (fun e acc => insertState e.1 e.2 acc) []

/-- Place the label `i`. -/
def stepLayer (w : ℕ → Bool → ℕ) (i : ℕ) (L : List (State × List ℕ)) : List (State × List ℕ) :=
  mergeLayer (L.flatMap fun e => (minimalCells e.1.1).map fun x =>
    ((e.1.1.erase x, some x.1),
      shiftPoly (match e.1.2 with
        | none => 0
        | some r => w i (decide (r < x.1))) e.2))

/-- Place `k` labels, starting at the label `i`. -/
def runLayers (w : ℕ → Bool → ℕ) : ℕ → ℕ → List (State × List ℕ) → List (State × List ℕ)
  | 0, _, L => L
  | k + 1, i, L => runLayers w k (i + 1) (stepLayer w i L)

/-- The distribution of the statistic over the linear extensions of the cells. -/
def distribution (w : ℕ → Bool → ℕ) (R : List Cell) : List ℕ :=
  (runLayers w R.length 0 [((R, none), [1])]).foldr (fun e acc => addPoly e.2 acc) []

/-! ### Correctness -/

/-- The number of completions of a state with statistic `m`. -/
def completions (w : ℕ → Bool → ℕ) (k i : ℕ) (s : State) (m : ℕ) : ℕ :=
  (extensions k s.1).countP fun l => stat w i s.2 l == m

/-- The number of tableaux with statistic `m` represented by a layer. -/
def layerCount (w : ℕ → Bool → ℕ) (k i : ℕ) (L : List (State × List ℕ)) (m : ℕ) : ℕ :=
  (L.map fun e => ∑ a ∈ range (m + 1), e.2.getD a 0 * completions w k i e.1 (m - a)).sum

theorem layerCount_insert (w : ℕ → Bool → ℕ) (k i : ℕ) (s : State) (p : List ℕ)
    (L : List (State × List ℕ)) (m : ℕ) :
    layerCount w k i (insertState s p L) m = layerCount w k i ((s, p) :: L) m := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨t, q⟩ := e
    unfold insertState
    split_ifs with h
    · subst h
      simp only [layerCount, List.map_cons, List.sum_cons, getD_addPoly, add_mul, sum_add_distrib]
      ring
    · simp only [layerCount, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

theorem layerCount_merge (w : ℕ → Bool → ℕ) (k i : ℕ) (L : List (State × List ℕ)) (m : ℕ) :
    layerCount w k i (mergeLayer L) m = layerCount w k i L m := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change layerCount w k i (insertState e.1 e.2 (mergeLayer L)) m = _
    rw [layerCount_insert]
    simp only [layerCount, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem countP_flatMap' {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- One cell placed: the completions of a state split over the next cell. -/
theorem completions_succ (w : ℕ → Bool → ℕ) (k i : ℕ) (s : State) (m : ℕ) :
    completions w (k + 1) i s m
      = ((minimalCells s.1).map fun x =>
          let c := match s.2 with
            | none => 0
            | some r => w i (decide (r < x.1))
          if c ≤ m then completions w k (i + 1) (s.1.erase x, some x.1) (m - c) else 0).sum := by
  unfold completions
  rw [extensions, countP_flatMap']
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [List.countP_map]
  simp only [Function.comp_def, stat]
  set c := (match s.2 with
    | none => 0
    | some r => w i (decide (r < x.1))) with hc
  split_ifs with h
  · refine List.countP_congr fun l _ => ?_
    simp only [beq_iff_eq]
    omega
  · refine List.countP_eq_zero.2 fun l _ => ?_
    simp only [beq_iff_eq]
    omega

theorem sum_shift (p : List ℕ) (g : ℕ → ℕ) (c m : ℕ) :
    ∑ a ∈ range (m + 1), (shiftPoly c p).getD a 0 * g (m - a)
      = ∑ a ∈ range (m + 1), p.getD a 0 * (if c ≤ m - a then g (m - a - c) else 0) := by
  simp only [getD_shiftPoly, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun a _ => a - c) (fun a _ => a + c) (fun a ha => ?_) (fun a ha => ?_)
    (fun a ha => ?_) (fun a _ => ?_) fun a ha => ?_
  · simp only [mem_filter, mem_range] at ha ⊢
    omega
  · simp only [mem_filter, mem_range] at ha ⊢
    omega
  · simp only [mem_filter, mem_range] at ha
    omega
  · omega
  · simp only [mem_filter, mem_range] at ha
    rw [show m - (a - c) - c = m - a by omega]

theorem layerCount_append (w : ℕ → Bool → ℕ) (k i : ℕ) (L L' : List (State × List ℕ)) (m : ℕ) :
    layerCount w k i (L ++ L') m = layerCount w k i L m + layerCount w k i L' m := by
  simp [layerCount]

theorem layerCount_step (w : ℕ → Bool → ℕ) (k i : ℕ) (L : List (State × List ℕ)) (m : ℕ) :
    layerCount w k (i + 1) (stepLayer w i L) m = layerCount w (k + 1) i L m := by
  unfold stepLayer
  rw [layerCount_merge]
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.flatMap_cons, layerCount_append, ih]
    conv_rhs => rw [layerCount, List.map_cons, List.sum_cons, ← layerCount]
    congr 1
    obtain ⟨s, p⟩ := e
    simp only [completions_succ]
    induction minimalCells s.1 with
    | nil => simp [layerCount]
    | cons x X ihX =>
      simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
      rw [← ihX]
      conv_lhs => rw [layerCount, List.map_cons, List.sum_cons, ← layerCount]
      congr 1
      exact sum_shift p (fun t => completions w k (i + 1) (s.1.erase x, some x.1) t) _ m

theorem layerCount_run (w : ℕ → Bool → ℕ) (k i : ℕ) (L : List (State × List ℕ)) (m : ℕ) :
    layerCount w 0 (i + k) (runLayers w k i L) m = layerCount w k i L m := by
  induction k generalizing i L with
  | zero => rfl
  | succ k ih =>
    rw [runLayers, show i + (k + 1) = i + 1 + k by omega, ih, layerCount_step]

theorem completions_zero (w : ℕ → Bool → ℕ) (i : ℕ) (s : State) (m : ℕ) :
    completions w 0 i s m = if m = 0 then 1 else 0 := by
  unfold completions
  rw [extensions]
  cases m <;> simp [stat]

theorem getD_distribution (w : ℕ → Bool → ℕ) (R : List Cell) (m : ℕ) :
    (distribution w R).getD m 0 = (extensions R.length R).countP fun l => stat w 0 none l == m := by
  have final : ∀ L : List (State × List ℕ), ∀ i,
      (L.foldr (fun e acc => addPoly e.2 acc) []).getD m 0 = layerCount w 0 i L m := by
    intro L i
    induction L with
    | nil => simp [layerCount]
    | cons e L ih =>
      rw [List.foldr_cons, getD_addPoly, ih]
      simp only [layerCount, List.map_cons, List.sum_cons, completions_zero]
      congr 1
      rw [sum_eq_single m]
      · simp
      · intro a ha h
        rw [mem_range] at ha
        rw [ite_eq_right (by omega), mul_zero]
      · simp
  rw [distribution, final _ (0 + R.length), layerCount_run]
  simp only [layerCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [sum_eq_single 0]
  · simp [completions]
  · intro a _ h
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp
  · simp

/-! ### Linear extensions are standard tableaux -/

/-- A list in label order: no later cell is weakly northwest of an earlier one. -/
def LabelOrdered (l : List Cell) : Prop := l.Pairwise fun a b => ¬ (b.1 ≤ a.1 ∧ b.2 ≤ a.2)

theorem mem_minimalCells {R : List Cell} {x : Cell} :
    x ∈ minimalCells R ↔ x ∈ R ∧ ∀ y ∈ R, y.1 ≤ x.1 → y.2 ≤ x.2 → y = x := by
  rw [minimalCells, List.mem_filter, List.all_eq_true]
  simp only [decide_eq_true_eq]

theorem mem_extensions : ∀ (k : ℕ) (R : List Cell), R.Nodup → R.length = k → ∀ l,
    l ∈ extensions k R ↔ l.Perm R ∧ LabelOrdered l := by
  intro k
  induction k with
  | zero =>
    intro R _ h l
    rw [List.length_eq_zero_iff] at h
    subst h
    simp only [extensions, List.mem_singleton, List.perm_nil]
    exact ⟨fun h => ⟨h, h ▸ List.Pairwise.nil⟩, And.left⟩
  | succ k ih =>
    intro R nd len l
    simp only [extensions, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      rw [mem_minimalCells] at hx
      have len' : (R.erase x).length = k := by rw [List.length_erase_of_mem hx.1, len]; rfl
      obtain ⟨p, o⟩ := (ih _ (nd.erase x) len' t).1 ht
      refine ⟨(p.cons x).trans (List.perm_cons_erase hx.1).symm,
        List.pairwise_cons.2 ⟨fun y hy h => ?_, o⟩⟩
      have hy' := p.mem_iff.1 hy
      rw [nd.mem_erase_iff] at hy'
      exact hy'.1 (hx.2 y hy'.2 h.1 h.2)
    · rintro ⟨p, o⟩
      cases l with
      | nil =>
        have := p.length_eq
        simp [len] at this
      | cons x t =>
        have hx : x ∈ R := p.mem_iff.1 List.mem_cons_self
        obtain ⟨o1, o2⟩ := List.pairwise_cons.1 o
        refine ⟨x, mem_minimalCells.2 ⟨hx, fun y hy h1 h2 => ?_⟩, t, ?_, rfl⟩
        · rcases List.mem_cons.1 (p.mem_iff.2 hy) with h | h
          · exact h
          · exact absurd ⟨h1, h2⟩ (o1 y h)
        · have len' : (R.erase x).length = k := by rw [List.length_erase_of_mem hx, len]; rfl
          refine (ih _ (nd.erase x) len' t).2 ⟨?_, o2⟩
          exact (List.perm_cons x).1 (p.trans (List.perm_cons_erase hx))

theorem nodup_extensions : ∀ (k : ℕ) (R : List Cell), R.Nodup → (extensions k R).Nodup := by
  intro k
  induction k with
  | zero => intro R _; simp [extensions]
  | succ k ih =>
    intro R nd
    rw [extensions, List.nodup_flatMap]
    refine ⟨fun x _ => (ih _ (nd.erase x)).map fun a b h => (List.cons.inj h).2, ?_⟩
    have : (minimalCells R).Nodup := nd.filter _
    refine this.imp fun {a b} h => ?_
    refine List.disjoint_left.2 fun l hl hl' => h ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨t, -, e⟩ := List.mem_map.1 hl'
    exact (List.cons.inj e).1.symm

/-- The cells of a standard tableau in label order. -/
def labelList {D : Diagram} (T : D ≃ Fin D.card) : List Cell :=
  List.ofFn fun k => (T.symm k).1

section Tableaux

variable {D : Diagram} {R : List Cell}

/-- A standard filling as a bijection. -/
noncomputable def sytEquiv (T : SYT D) : D ≃ Fin D.card :=
  Equiv.ofBijective T.1 ((Fintype.bijective_iff_injective_and_card T.1).2
    ⟨T.2.2, by rw [Fintype.card_coe, Fintype.card_fin]⟩)

theorem sytEquiv_apply (T : SYT D) (x : D) : sytEquiv T x = T.1 x := rfl

theorem labelList_mem (nd : R.Nodup) (hR : R.toFinset = D) (T : SYT D) :
    labelList (sytEquiv T) ∈ extensions R.length R := by
  have len : R.length = D.card := by rw [← hR, List.toFinset_card_of_nodup nd]
  have nd' : (labelList (sytEquiv T)).Nodup :=
    List.nodup_ofFn.2 fun a b h => (sytEquiv T).symm.injective (Subtype.ext h)
  refine (mem_extensions _ R nd rfl _).2 ⟨(List.perm_ext_iff_of_nodup nd' nd).2 fun x => ?_, ?_⟩
  · rw [← List.mem_toFinset (l := R), hR, labelList, List.mem_ofFn]
    constructor
    · rintro ⟨k, rfl⟩
      exact ((sytEquiv T).symm k).2
    · intro h
      exact ⟨sytEquiv T ⟨x, h⟩, by simp⟩
  · rw [LabelOrdered, labelList, List.pairwise_ofFn]
    intro a b hab h
    have e : ∀ k, T.1 ((sytEquiv T).symm k) = k := fun k => (sytEquiv T).apply_symm_apply k
    have := (T.2.1 ((sytEquiv T).symm b) ((sytEquiv T).symm a) h.1 h.2).1
    simp only [e] at this
    exact absurd (Fin.lt_def.1 hab) (not_lt.2 this)

/-- Every linear extension is the label list of one standard tableau. -/
theorem exists_syt_of_mem (nd : R.Nodup) (hR : R.toFinset = D) {l : List Cell}
    (hl : l ∈ extensions R.length R) : ∃ T : SYT D, labelList (sytEquiv T) = l := by
  obtain ⟨p, o⟩ := (mem_extensions _ R nd rfl l).1 hl
  have nd' : l.Nodup := p.nodup_iff.2 nd
  have len : l.length = D.card := by rw [p.length_eq, ← hR, List.toFinset_card_of_nodup nd]
  have mem : ∀ x, x ∈ l ↔ x ∈ D := fun x => by rw [p.mem_iff, ← hR, List.mem_toFinset]
  have get_mem : ∀ k : Fin D.card, l[k.1]'(k.2.trans_eq len.symm) ∈ D := fun k =>
    (mem _).1 (List.getElem_mem _)
  set f : Fin D.card → D := fun k => ⟨l[k.1]'(k.2.trans_eq len.symm), get_mem k⟩ with hf
  have finj : Function.Injective f := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff nd').1 (congrArg Subtype.val h))
  set e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨finj, by rw [Fintype.card_coe, Fintype.card_fin]⟩) with he
  have val : ∀ x : D, l[(e.symm x).1]'((e.symm x).2.trans_eq len.symm) = x.1 := fun x =>
    congrArg Subtype.val (e.apply_symm_apply x)
  have mono : ∀ x y : D, x.1.1 ≤ y.1.1 → x.1.2 ≤ y.1.2 → x ≠ y → e.symm x < e.symm y := by
    intro x y h1 h2 hne
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => hne (e.symm.injective h)
    have := List.pairwise_iff_getElem.1 o (e.symm y) (e.symm x) ((e.symm y).2.trans_eq len.symm)
      ((e.symm x).2.trans_eq len.symm) h
    rw [val, val] at this
    exact this ⟨h1, h2⟩
  have ss : IsSemistandard D fun x => (e.symm x : ℕ) := by
    intro x y h1 h2
    refine ⟨?_, fun _ hr => ?_⟩
    · by_cases h : x = y
      · rw [h]
      · exact (Fin.lt_def.1 (mono x y h1 h2 h)).le
    · exact Fin.lt_def.1 (mono x y h1 h2 fun h => by subst h; exact lt_irrefl _ hr)
  refine ⟨⟨fun x => e.symm x, ss, e.symm.injective⟩, ?_⟩
  have inv : ∀ k : Fin D.card, (sytEquiv
      (⟨fun x => e.symm x, ss, e.symm.injective⟩ : SYT D)).symm k = e k := by
    intro k
    refine (Equiv.symm_apply_eq _).2 ?_
    exact (e.symm_apply_apply k).symm
  have l1 : (labelList (sytEquiv
      (⟨fun x => e.symm x, ss, e.symm.injective⟩ : SYT D))).length = l.length := by
    rw [labelList, List.length_ofFn, len]
  refine List.ext_getElem l1 fun k h1 h2 => ?_
  simp only [labelList, List.getElem_ofFn, inv]
  rfl

theorem labelList_injective : Function.Injective fun T : SYT D => labelList (sytEquiv T) := by
  intro T T' h
  have h' : (sytEquiv T).symm = (sytEquiv T').symm :=
    Equiv.ext fun k => Subtype.ext (congrFun (List.ofFn_injective h) k)
  have := congrArg Equiv.symm h'
  rw [Equiv.symm_symm, Equiv.symm_symm] at this
  exact Subtype.ext (funext fun x => Equiv.congr_fun this x)

/-- **Counting tableaux by a property of the label list.** -/
theorem card_syt_eq_countP (nd : R.Nodup) (hR : R.toFinset = D) (P : List Cell → Bool) :
    Nat.card {T : SYT D // P (labelList (sytEquiv T))} = (extensions R.length R).countP P := by
  classical
  have ndE := nodup_extensions R.length R nd
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (ndE.filter _),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun T _ => labelList (sytEquiv T)) (fun T hT => ?_)
    (fun a _ b _ h => labelList_injective h) fun l hl => ?_
  · rw [List.mem_toFinset, List.mem_filter]
    exact ⟨labelList_mem nd hR T, (mem_filter.1 hT).2⟩
  · rw [List.mem_toFinset, List.mem_filter] at hl
    obtain ⟨T, e⟩ := exists_syt_of_mem nd hR hl.1
    exact ⟨T, mem_filter.2 ⟨mem_univ _, e ▸ hl.2⟩, e⟩

/-! ### The descent statistics -/

theorem stat_eq_sum (w : ℕ → Bool → ℕ) : ∀ (l : List Cell) (i : ℕ) (r : ℤ),
    stat w i (some r) l = ∑ k ∈ range l.length,
      w (i + k) (decide (((r :: l.map Prod.fst).getD k 0) < ((l.map Prod.fst).getD k 0))) := by
  intro l
  induction l with
  | nil => simp [stat]
  | cons x l ih =>
    intro i r
    rw [stat, ih, List.length_cons, sum_range_succ', add_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [show i + 1 + k = i + (k + 1) by omega]
    rfl

/-- The statistic of a tableau is the sum of the weights of its positions. -/
theorem stat_labelList (w : ℕ → Bool → ℕ) (T : SYT D) :
    stat w 0 none (labelList (sytEquiv T))
      = ∑ i ∈ Ico 1 D.card, w i (decide (i ∈ desSet T.1)) := by
  set l := labelList (sytEquiv T) with hl
  have len : l.length = D.card := by simp [hl, labelList]
  have des : ∀ i ∈ Ico 1 D.card, decide (i ∈ desSet T.1)
      = decide ((l.map Prod.fst).getD (i - 1) 0 < (l.map Prod.fst).getD i 0) := by
    intro i hi
    have hI := mem_Ico.1 hi
    set x := (sytEquiv T).symm ⟨i - 1, by omega⟩ with hx
    set y := (sytEquiv T).symm ⟨i, hI.2⟩ with hy
    have gx : (l.map Prod.fst).getD (i - 1) 0 = x.1.1 := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, len]; omega), List.getElem_map]
      simp only [hl, labelList, List.getElem_ofFn]
      rfl
    have gy : (l.map Prod.fst).getD i 0 = y.1.1 := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, len]; omega), List.getElem_map]
      simp only [hl, labelList, List.getElem_ofFn]
      rfl
    have vx : (T.1 x : ℕ) = i - 1 :=
      congrArg Fin.val ((sytEquiv T).apply_symm_apply ⟨i - 1, by omega⟩)
    have vy : (T.1 y : ℕ) = i := congrArg Fin.val ((sytEquiv T).apply_symm_apply ⟨i, hI.2⟩)
    rw [gx, gy]
    refine decide_eq_decide.2 ?_
    unfold desSet
    rw [mem_filter, and_iff_right hi]
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      have e1 : a = x := T.2.2 (Fin.ext (by omega))
      have e2 : b = y := T.2.2 (Fin.ext (by omega))
      rwa [e1, e2] at h
    · exact fun h => ⟨x, y, by omega, vy, h⟩
  cases hc : l with
  | nil =>
    have : D.card = 0 := by rw [← len, hc]; rfl
    simp [stat, this]
  | cons x t =>
    have n : D.card = t.length + 1 := by rw [← len, hc]; rfl
    have e : Ico 1 D.card = Ico 1 (t.length + 1) := by rw [n]
    rw [stat, zero_add, zero_add, stat_eq_sum, e, sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [des (1 + k) (mem_Ico.2 ⟨by omega, by omega⟩), hc, show 1 + k - 1 = k by omega,
      add_comm 1 k]
    rfl

/-- **The number of standard tableaux with a given value of an additive descent statistic** is
the coefficient computed by `distribution`. -/
theorem card_syt_stat (nd : R.Nodup) (hR : R.toFinset = D) (w : ℕ → Bool → ℕ) (m : ℕ) :
    Nat.card {T : SYT D // ∑ i ∈ Ico 1 D.card, w i (decide (i ∈ desSet T.1)) = m}
      = (distribution w R).getD m 0 := by
  rw [getD_distribution, ← card_syt_eq_countP nd hR]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun T => ?_)
  rw [stat_labelList, beq_iff_eq]

/-- The exact descent count: no position disagrees with `S`. -/
theorem descentCount_eq_distribution (nd : R.Nodup) (hR : R.toFinset = D) {S : Finset ℕ}
    (hS : S ⊆ Ico 1 D.card) :
    descentCount D S
      = (distribution (fun i b => if b = decide (i ∈ S) then 0 else 1) R).getD 0 0 := by
  rw [← card_syt_stat nd hR]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun T => ?_)
  rw [sum_eq_zero_iff]
  constructor
  · intro h i _
    rw [ite_eq_left (by rw [h])]
  · intro h
    ext i
    by_cases hi : i ∈ Ico 1 D.card
    · have := h i hi
      split_ifs at this with e
      exact decide_eq_decide.1 e
    · exact ⟨fun h => absurd (desSet_subset _ h) hi, fun h => absurd (hS h) hi⟩

/-- The number of standard tableaux. -/
theorem card_syt_eq_distribution (nd : R.Nodup) (hR : R.toFinset = D) :
    Nat.card (SYT D) = (distribution (fun _ _ => 0) R).getD 0 0 := by
  rw [← card_syt_stat nd hR]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun T => sum_const_zero).symm

end Tableaux

end SkewExistenceAyb.Components
