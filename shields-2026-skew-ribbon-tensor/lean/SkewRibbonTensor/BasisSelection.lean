/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Defs

/-!
# Independent-row basis selection

The greedy selector and periodic-kernel rank bound used in `cor:basis`.
-/

namespace SkewRibbonTensor

open Finset

/-! ### Independent-row basis selection (`cor:basis`) -/

/-- The subspace `W_D` of `D`-periodic words of length `m` over `b` target orbits. -/
def periodicSubspace (b m D : ℕ) (hD : 0 < D) (hDm : D ∣ m) :
    Submodule ℚ (Fin b × Fin m → ℚ) where
  carrier := {w | ∀ (t : Fin b) (j : Fin m),
    w (t, j) = w (t, ⟨j.val % D, lt_of_lt_of_le (Nat.mod_lt j.val hD)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j) hDm)⟩)}
  add_mem' ha hb t j := by simp [ha t j, hb t j]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha t j := by simp [ha t j]

/-- Any `D`-periodic word has vanishing differences at displacement `k` whenever `D ∣ k`,
both in the direct and reversed positions. -/
lemma periodic_diff_eq_zero {b m D : ℕ} {hD : 0 < D} {hDm : D ∣ m}
    {w : Fin b × Fin m → ℚ} (hw : w ∈ periodicSubspace b m D hD hDm)
    {k j : ℕ} (hDk : D ∣ k) (hjk : j + k < m) (t : Fin b) :
    w (t, ⟨j + k, hjk⟩) - w (t, ⟨j, by omega⟩) = 0 ∧
    w (t, ⟨m - 1 - (j + k), by omega⟩) - w (t, ⟨m - 1 - j, by omega⟩) = 0 := by
  have hDm_le : D ≤ m := Nat.le_of_dvd (by omega) hDm; obtain ⟨q, rfl⟩ := hDk
  have h1 : (j + D * q) % D = j % D := by rw [mul_comm, Nat.add_mul_mod_self_right]
  have h2 : (m - 1 - (j + D * q)) % D = (m - 1 - j) % D := by
    rw [show m - 1 - j = (m - 1 - (j + D * q)) + D * q by omega, Nat.add_mul_mod_self_left]
  exact ⟨by rw [hw t ⟨j + D * q, hjk⟩, hw t ⟨j, by omega⟩,
      show (⟨(j + D * q) % D, lt_of_lt_of_le (Nat.mod_lt _ hD) hDm_le⟩ : Fin m) =
        ⟨j % D, lt_of_lt_of_le (Nat.mod_lt _ hD) hDm_le⟩ from Fin.ext h1, sub_self],
    by rw [hw t ⟨m - 1 - (j + D * q), by omega⟩, hw t ⟨m - 1 - j, by omega⟩,
      show (⟨(m - 1 - (j + D * q)) % D, lt_of_lt_of_le (Nat.mod_lt _ hD) hDm_le⟩ : Fin m) =
        ⟨(m - 1 - j) % D, lt_of_lt_of_le (Nat.mod_lt _ hD) hDm_le⟩ from Fin.ext h2, sub_self]⟩

open Classical in
/-- Auxiliary greedy independent-row selector tracking current index and accumulated span. -/
noncomputable def selectIndepAux {V : Type*} [AddCommGroup V] [Module ℚ V] :
    List V → ℕ → Submodule ℚ V → List ℕ
  | [], _, _ => []
  | φ :: rest, idx, S => if φ ∈ S then selectIndepAux rest (idx + 1) S
      else idx :: selectIndepAux rest (idx + 1) (S ⊔ Submodule.span ℚ {φ})

open Classical in
/-- Greedy selection of linearly independent indices from a list of linear forms. -/
noncomputable def selectIndep {V : Type*} [AddCommGroup V] [Module ℚ V] (forms : List V) :
    List ℕ := selectIndepAux forms 0 ⊥

lemma selectIndepAux_mem {V : Type*} [AddCommGroup V] [Module ℚ V]
    (rest : List V) (idx : ℕ) (S : Submodule ℚ V) :
    ∀ k ∈ selectIndepAux rest idx S, idx ≤ k ∧ k < idx + rest.length := by
  induction rest generalizing idx S with
  | nil => simp [selectIndepAux]
  | cons φ rest ih =>
    intro k hk; rw [selectIndepAux] at hk; simp only [List.length_cons]; split_ifs at hk
    · have := ih (idx + 1) S k hk; omega
    · rcases List.mem_cons.mp hk with rfl | hk'
      · omega
      · have := ih (idx + 1) (S ⊔ Submodule.span ℚ {φ}) k hk'; omega

lemma selectIndep_lt {V : Type*} [AddCommGroup V] [Module ℚ V] (forms : List V) :
    ∀ k ∈ selectIndep forms, k < forms.length := fun k hk => by
  have := (selectIndepAux_mem forms 0 ⊥ k hk).2; omega

private def listGetD {V : Type*} [Zero V] (l : List V) (i : ℕ) : V :=
  if h : i < l.length then l[i] else 0

private lemma listGetD_eq {V : Type*} [Zero V] {l : List V} {i : ℕ} (hi : i < l.length) :
    listGetD l i = l[i] := dite_eq_left hi

private lemma linearIndependent_list_congr {V : Type*} [AddCommGroup V] [Module ℚ V]
    {l₁ l₂ : List V} (h : l₁ = l₂)
    (hli : LinearIndependent ℚ (fun i : Fin l₁.length => l₁[i.val]'i.isLt)) :
    LinearIndependent ℚ (fun i : Fin l₂.length => l₂[i.val]'i.isLt) := by subst h; exact hli

private lemma linearIndependent_append_singleton {V : Type*} [AddCommGroup V] [Module ℚ V]
    {acc : List V} (hacc : LinearIndependent ℚ (fun i : Fin acc.length => acc[i.val]'i.isLt))
    {φ : V} (hφ : φ ∉ Submodule.span ℚ {x | x ∈ acc}) :
    LinearIndependent ℚ (fun i : Fin (acc ++ [φ]).length => (acc ++ [φ])[i.val]'i.isLt) := by
  rw [Fintype.linearIndependent_iff] at hacc ⊢; intro g hg
  have hlen : (acc ++ [φ]).length = acc.length + 1 := List.length_append
  let g' : Fin (acc.length + 1) → ℚ := fun i => g ⟨i.val, by omega⟩
  have hg' : (∑ i : Fin acc.length, g' (Fin.castSucc i) • acc[i.val]'i.isLt) +
      g' (Fin.last acc.length) • φ = 0 := by
    rw [show (∑ i : Fin (acc ++ [φ]).length, g i • (acc ++ [φ])[i.val]'i.isLt) =
        ∑ i : Fin (acc.length + 1), g' i • (acc ++ [φ])[i.val]'(by omega) from
      Fintype.sum_equiv (finCongr hlen) _ _ (fun i => by simp [g']), Fin.sum_univ_castSucc] at hg
    rw [show (∑ i : Fin acc.length,
          g' (Fin.castSucc i) • (acc ++ [φ])[(Fin.castSucc i).val]'(by omega)) =
        ∑ i : Fin acc.length, g' (Fin.castSucc i) • acc[i.val]'i.isLt from
      Finset.sum_congr rfl (fun i _ => by congr 1; exact List.getElem_append_left i.isLt),
      show (acc ++ [φ])[(Fin.last acc.length).val]'(by omega) = φ by
        simp only [Fin.val_last, List.getElem_append_right (le_refl acc.length),
          Nat.sub_self, List.getElem_singleton]] at hg; exact hg
  have hlast0 : g' (Fin.last acc.length) = 0 := by
    by_contra hne; apply hφ
    have h1 : g' (Fin.last acc.length) • φ =
        -∑ i : Fin acc.length, g' (Fin.castSucc i) • acc[i.val]'i.isLt :=
      eq_neg_of_add_eq_zero_right hg'
    rw [show φ = -(g' (Fin.last acc.length))⁻¹ •
        ∑ i : Fin acc.length, g' (Fin.castSucc i) • acc[i.val]'i.isLt from by
      rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (List.getElem_mem i.isLt)))
  rw [hlast0, zero_smul, add_zero] at hg'
  have hhead0 := hacc (fun i => g' (Fin.castSucc i)) hg'
  intro i; by_cases hi : i.val < acc.length
  · simpa [g'] using hhead0 ⟨i.val, hi⟩
  · have hi_eq : i.val = acc.length := by have := i.isLt; omega
    have hgi : g i = g' (Fin.last acc.length) := congrArg g (Fin.ext (by simp [hi_eq]))
    rw [hgi]; exact hlast0

private lemma selectIndepAux_linearIndependent {V : Type*} [AddCommGroup V] [Module ℚ V]
    (rest : List V) (idx : ℕ) (acc : List V) (f : ℕ → V)
    (hf : ∀ (j : ℕ) (hj : j < rest.length), f (idx + j) = rest[j])
    (hacc : LinearIndependent ℚ (fun i : Fin acc.length => acc[i.val]'i.isLt)) :
    let K := selectIndepAux rest idx (Submodule.span ℚ {x | x ∈ acc})
    LinearIndependent ℚ
      (fun i : Fin (acc ++ K.map f).length => (acc ++ K.map f)[i.val]'i.isLt) := by
  induction rest generalizing idx acc with
  | nil => exact linearIndependent_list_congr (by simp [selectIndepAux]) hacc
  | cons φ rest ih =>
    have hf0 : f idx = φ := by simpa using hf 0 (Nat.zero_lt_succ _)
    have hf' : ∀ (j : ℕ) (hj : j < rest.length), f (idx + 1 + j) = rest[j] := fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf (j + 1) (Nat.succ_lt_succ hj)
    by_cases hmem : φ ∈ Submodule.span ℚ {x | x ∈ acc}
    · exact linearIndependent_list_congr (by rw [selectIndepAux, ite_eq_left hmem])
        (ih (idx + 1) acc hf' hacc)
    · have hspan : Submodule.span ℚ {x | x ∈ acc} ⊔ Submodule.span ℚ {φ} =
          Submodule.span ℚ {x | x ∈ acc ++ [φ]} := by
        rw [show ({x | x ∈ acc ++ [φ]} : Set V) = {x | x ∈ acc} ∪ {φ} by ext; simp; tauto,
          Submodule.span_union]
      have hrec := ih (idx + 1) (acc ++ [φ]) hf' (linearIndependent_append_singleton hacc hmem)
      rw [← hspan] at hrec
      exact linearIndependent_list_congr (by
        rw [selectIndepAux, ite_eq_right hmem, List.map_cons, hf0, List.append_assoc]; rfl) hrec

/-- The selected forms in `selectIndep forms` are linearly independent over `ℚ`. -/
theorem selectIndep_linearIndependent {V : Type*} [AddCommGroup V] [Module ℚ V] (forms : List V) :
    LinearIndependent ℚ (fun i : Fin (selectIndep forms).length =>
      forms[(selectIndep forms)[i.val]'i.isLt]'(selectIndep_lt forms _ (List.getElem_mem _))) := by
  classical
  let f : ℕ → V := listGetD forms
  have h0 : LinearIndependent ℚ (fun i : Fin ([] : List V).length => ([] : List V)[i.val]'i.isLt) :=
    by rw [Fintype.linearIndependent_iff]; intro _ _ i; exact Fin.elim0 i
  have hmain := selectIndepAux_linearIndependent forms 0 [] f
    (fun j hj => by simp [f, listGetD_eq hj]) h0
  dsimp only at hmain; let L := (selectIndep forms).map f
  let e : Fin (selectIndep forms).length ≃ Fin L.length := finCongr (List.length_map f).symm
  rw [show (fun i : Fin (selectIndep forms).length =>
      forms[(selectIndep forms)[i.val]'i.isLt]'(selectIndep_lt forms _ (List.getElem_mem _))) =
      (fun i : Fin L.length => L[i.val]'i.isLt) ∘ e from funext fun i => by
    simp only [Function.comp_apply, e, finCongr_apply, L, List.getElem_map, f]
    exact (listGetD_eq (selectIndep_lt forms _ (List.getElem_mem _))).symm]
  exact (linearIndependent_list_congr (by simp [L, selectIndep]) hmain).comp
    (fun i => e i) e.injective

private lemma selectIndepAux_mem_span_prefix {V : Type*} [AddCommGroup V] [Module ℚ V]
    (rest : List V) (idx : ℕ) (S : Submodule ℚ V) (f : ℕ → V)
    (hf : ∀ (j : ℕ) (hj : j < rest.length), f (idx + j) = rest[j]) :
    ∀ (j : ℕ) (hj : j < rest.length),
      rest[j] ∈ S ⊔ Submodule.span ℚ
        {v | ∃ k ∈ selectIndepAux rest idx S, k ≤ idx + j ∧ f k = v} := by
  induction rest generalizing idx S with
  | nil => intro j hj; simp at hj
  | cons φ rest ih =>
    intro j hj;     have hf0 : f idx = φ := by simpa using hf 0 (Nat.zero_lt_succ _)
    have hf' : ∀ (k : ℕ) (hk : k < rest.length), f (idx + 1 + k) = rest[k] := fun k hk => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf (k + 1) (Nat.succ_lt_succ hk)
    rw [selectIndepAux]; cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]; split_ifs with hmem
      · exact Submodule.mem_sup_left hmem
      · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
        exact ⟨idx, List.mem_cons_self, le_rfl, hf0⟩
    | succ j' =>
      simp only [List.getElem_cons_succ]; have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      split_ifs with hmem
      · exact (sup_le_sup_left (Submodule.span_mono (by
          rintro v ⟨k, hk, hle, hkv⟩; exact ⟨k, hk, by omega, hkv⟩)) S) (ih (idx + 1) S hf' j' hj')
      · have hle_sup : (S ⊔ Submodule.span ℚ {φ}) ⊔ Submodule.span ℚ
            {v | ∃ k ∈ selectIndepAux rest (idx + 1) (S ⊔ Submodule.span ℚ {φ}),
              k ≤ idx + 1 + j' ∧ f k = v} ≤
            S ⊔ Submodule.span ℚ
              {v | ∃ k ∈ idx :: selectIndepAux rest (idx + 1) (S ⊔ Submodule.span ℚ {φ}),
                k ≤ idx + (j' + 1) ∧ f k = v} :=
          sup_le (sup_le le_sup_left (Submodule.span_le.mpr fun v hv => by
            rw [Set.mem_singleton_iff] at hv; subst hv
            refine Submodule.mem_sup_right (Submodule.subset_span ?_)
            exact ⟨idx, List.mem_cons_self, by omega, hf0⟩))
            (le_trans (Submodule.span_mono (by
              rintro v ⟨k, hk, hle, hkv⟩; exact ⟨k, List.mem_cons_of_mem _ hk, by omega, hkv⟩))
              le_sup_right)
        exact hle_sup (ih (idx + 1) (S ⊔ Submodule.span ℚ {φ}) hf' j' hj')

/-- Every form at index `idx` lies in the span of the forms kept at indices `≤ idx`. -/
theorem selectIndep_mem_span_prefix {V : Type*} [AddCommGroup V] [Module ℚ V]
    (forms : List V) {idx : ℕ} (hidx : idx < forms.length) :
    forms[idx] ∈ Submodule.span ℚ
      {v | ∃ k ∈ selectIndep forms, k ≤ idx ∧ ∃ hk : k < forms.length, forms[k] = v} := by
  classical
  have hsub : {v | ∃ k ∈ selectIndep forms, k ≤ idx ∧ listGetD forms k = v} ⊆
      {v | ∃ k ∈ selectIndep forms, k ≤ idx ∧ ∃ hk : k < forms.length, forms[k] = v} := by
    rintro v ⟨k, hk, hle, hkv⟩; have hk_lt := selectIndep_lt forms k hk
    exact ⟨k, hk, hle, hk_lt, by rw [← hkv, listGetD_eq hk_lt]⟩
  refine Submodule.span_mono hsub ?_
  have h := selectIndepAux_mem_span_prefix forms 0 ⊥ (listGetD forms)
    (fun j hj => by simp [listGetD_eq hj]) idx hidx
  rw [bot_sup_eq, Nat.zero_add] at h
  exact h

private noncomputable def dualFinEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    ((α → ℚ) →ₗ[ℚ] ℚ) ≃ₗ[ℚ] (α → ℚ) where
  toFun φ i := φ (Pi.single i 1)
  invFun c :=
    { toFun := fun v => ∑ i : α, c i * v i
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.mul_sum, smul_eq_mul, mul_left_comm] }
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv φ := LinearMap.ext fun v => by
    conv_rhs => rw [show v = ∑ i : α, v i • Pi.single i (1 : ℚ) by
      ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ j) h]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, mul_comm]
  right_inv c := by
    ext j; simp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h

private lemma finrank_dual_fin_prod (b k : ℕ) :
    Module.finrank ℚ ((Fin b × Fin k → ℚ) →ₗ[ℚ] ℚ) = b * k := by
  rw [(dualFinEquiv (Fin b × Fin k)).finrank_eq, Module.finrank_eq_card_basis
    (Pi.basisFun ℚ (Fin b × Fin k)), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma linearIndependent_comp_injective {M N : Type*}
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    {n : ℕ} {v : Fin n → M} (hv : LinearIndependent ℚ v) (f : M →ₗ[ℚ] N)
    (hf : Function.Injective f) : LinearIndependent ℚ (f ∘ v) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢; intro g hg
  exact hv g (hf (by simpa only [Function.comp_apply, map_sum, map_smul, map_zero] using hg))

/-- Linear-algebra core of `cor:basis`: greedy independent-row selection from linear forms
vanishing on `D`-periodic words produces at most `b * (m - D)` linearly independent rows, and
retains a witness in the same batch at any first nonzero evaluation. -/
theorem basis_selector {b m D : ℕ} (hD : 0 < D) (hDm : D ∣ m)
    (forms : List ((Fin b × Fin m → ℚ) →ₗ[ℚ] ℚ))
    (hvan : ∀ φ ∈ forms, ∀ w ∈ periodicSubspace b m D hD hDm, φ w = 0) :
    let kept := selectIndep forms
    kept.length ≤ b * (m - D) ∧
    LinearIndependent ℚ
      (fun i : Fin kept.length =>
        forms[kept[i.val]'i.isLt]'(selectIndep_lt forms _ (List.getElem_mem _))) ∧
    (∀ (w : Fin b × Fin m → ℚ) {idx : ℕ} (hidx : idx < forms.length),
      forms[idx] w ≠ 0 →
      ∃ k ∈ kept, ∃ hk : k < forms.length, k ≤ idx ∧ forms[k] w ≠ 0) ∧
    (∀ (w : Fin b × Fin m → ℚ) {j₀ idx : ℕ} (hidx : idx < forms.length),
      (∀ i < j₀, (hi : i < forms.length) → forms[i] w = 0) →
      forms[idx] w ≠ 0 →
      ∃ k ∈ kept, ∃ hk : k < forms.length, j₀ ≤ k ∧ k ≤ idx ∧ forms[k] w ≠ 0) := by
  classical
  dsimp only; set kept := selectIndep forms
  have hli := selectIndep_linearIndependent forms
  have hlen : kept.length ≤ b * (m - D) := by
    by_cases hm0 : m = 0
    · subst hm0
      have hforms0 : ∀ φ ∈ forms, φ = 0 := fun φ _ => LinearMap.ext fun w => by
        rw [show w = 0 from funext fun ⟨_, j⟩ => Fin.elim0 j, map_zero, LinearMap.zero_apply]
      have hzero : kept = [] := by
        cases hkept : kept with
        | nil => rfl
        | cons k _ =>
          exfalso; have hk : k ∈ kept := hkept ▸ List.mem_cons_self
          obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hk
          have hφ0 := hforms0 (forms[k]'(selectIndep_lt forms k hk)) (List.getElem_mem _)
          let i₀ : Fin kept.length := ⟨i, hi_lt⟩
          let g : Fin kept.length → ℚ := Pi.single i₀ 1
          have hsum0 : ∑ j : Fin kept.length, g j •
              (forms[kept[j.val]'j.isLt]'(selectIndep_lt forms _ (List.getElem_mem _))) = 0 := by
            rw [Finset.sum_eq_single i₀]
            · simp [g, i₀, hi_eq, hφ0]
            · intro j _ hj; simp [g, Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          have hpi := (Fintype.linearIndependent_iff.mp hli) g hsum0 i₀; simp [g] at hpi
      simp [hzero]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hDm_le : D ≤ m := Nat.le_of_dvd hmpos hDm
      let W := periodicSubspace b m D hD hDm
      let res : ((Fin b × Fin m → ℚ) →ₗ[ℚ] ℚ) →ₗ[ℚ] (W →ₗ[ℚ] ℚ) :=
        { toFun := fun φ => φ.comp W.subtype, map_add' := fun _ _ => LinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
      let ι : (Fin b × Fin (m - D) → ℚ) →ₗ[ℚ] (Fin b × Fin m → ℚ) :=
        { toFun := fun v (t, j) => if h : D ≤ j.val then v (t, ⟨j.val - D, by omega⟩) else 0
          map_add' := fun _ _ => by ext ⟨t, j⟩; dsimp; split_ifs <;> simp
          map_smul' := fun _ _ => by ext ⟨t, j⟩; dsimp; split_ifs <;> simp }
      let Ψ : LinearMap.ker res →ₗ[ℚ] ((Fin b × Fin (m - D) → ℚ) →ₗ[ℚ] ℚ) :=
        { toFun := fun φ => φ.1.comp ι, map_add' := fun _ _ => LinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
      have hΨ_inj : Function.Injective Ψ := by
        intro ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ heq; refine Subtype.ext (LinearMap.ext fun w => ?_)
        let v_of (w : Fin b × Fin m → ℚ) : Fin b × Fin (m - D) → ℚ := fun (t, k) =>
          w (t, ⟨D + k.val, by omega⟩) -
            w (t, ⟨(D + k.val) % D, lt_of_lt_of_le (Nat.mod_lt _ hD) hDm_le⟩)
        have hdiff_mem : ∀ φ ∈ LinearMap.ker res, φ w = φ (ι (v_of w)) := fun φ hφ => by
          let w_per : Fin b × Fin m → ℚ := fun (t, j) =>
            w (t, ⟨j.val % D, lt_of_lt_of_le (Nat.mod_lt _ hD) hDm_le⟩)
          have hφ_per : φ w_per = 0 := by
            simpa [res] using LinearMap.congr_fun (LinearMap.mem_ker.mp hφ)
              ⟨w_per, fun t j => by dsimp [w_per]; congr 2; ext; exact (Nat.mod_mod j.val D).symm⟩
          have hdecomp : w - w_per = ι (v_of w) := by
            ext ⟨t, j⟩; dsimp [ι, v_of, w_per]; split_ifs with hj
            · have hsub : D + (j.val - D) = j.val := by omega
              rw [show (⟨D + (j.val - D), by omega⟩ : Fin m) = j from Fin.ext hsub,
                show (⟨(D + (j.val - D)) % D, lt_of_lt_of_le (Nat.mod_lt _ hD) hDm_le⟩ : Fin m) =
                  ⟨j.val % D, lt_of_lt_of_le (Nat.mod_lt _ hD) hDm_le⟩ from
                  Fin.ext (by dsimp only; rw [hsub])]
            · rw [show (⟨j.val % D, lt_of_lt_of_le (Nat.mod_lt _ hD) hDm_le⟩ : Fin m) = j from
                Fin.ext (Nat.mod_eq_of_lt (by omega)), sub_self]
          rw [← hdecomp, map_sub, hφ_per, sub_zero]
        rw [hdiff_mem φ₁ hφ₁, hdiff_mem φ₂ hφ₂]; simpa [Ψ] using LinearMap.congr_fun heq (v_of w)
      let v_ker : Fin kept.length → LinearMap.ker res := fun i =>
        ⟨forms[kept[i.val]'i.isLt]'(selectIndep_lt forms _ (List.getElem_mem _)),
          LinearMap.mem_ker.mpr (LinearMap.ext fun ⟨w, hw⟩ => hvan _ (List.getElem_mem _) w hw)⟩
      have hli_ker : LinearIndependent ℚ v_ker := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact (Fintype.linearIndependent_iff.mp hli) g
          (by simpa [v_ker] using congrArg Subtype.val hg)
      have hcard := (linearIndependent_comp_injective hli_ker Ψ hΨ_inj).fintype_card_le_finrank
      rwa [Fintype.card_fin, finrank_dual_fin_prod] at hcard
  have hprefix : ∀ (w : Fin b × Fin m → ℚ) {idx : ℕ} (hidx : idx < forms.length), forms[idx] w ≠ 0 →
      ∃ k ∈ kept, ∃ hk : k < forms.length, k ≤ idx ∧ forms[k] w ≠ 0 := fun w _ hidx hne => by
    by_contra hnone; push Not at hnone
    exact hne (Submodule.span_induction (fun _ ⟨k, hk, hle, hklt, hkv⟩ => hkv ▸ hnone k hk hklt hle)
      (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy]) (fun _ _ _ hx => by simp [hx])
      (selectIndep_mem_span_prefix forms hidx))
  exact ⟨hlen, hli, hprefix, fun w _ idx hidx hbefore hne =>
    let ⟨k, hk, hklt, hle, hkne⟩ := hprefix w hidx hne
    ⟨k, hk, hklt, by by_contra hlt; exact hkne (hbefore k (by omega) hklt), hle, hkne⟩⟩

end SkewRibbonTensor
