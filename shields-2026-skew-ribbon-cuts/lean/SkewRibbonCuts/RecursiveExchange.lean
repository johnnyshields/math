/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Exchange

/-!
# The first forbidden stop

`lem:exchange` in `sec:exchange` of `shields-2026-skew-ribbon-cuts.tex`.
The inverse is the same recursion with the output arms interchanged. The fuel bounds
only the unconsumed weight; the two offsets in the invariant are absolute.
-/
namespace SkewRibbonCuts.Exchange

noncomputable section

/-- A list of positive parts with every nonempty partial sum allowed. -/
def Legal (μ : ℕ → Prop) : List ℕ → Prop
  | [] => True
  | a :: l => 0 < a ∧ μ a ∧ Legal (shift μ a) l

open Classical in
/-- Split immediately after the first stop outside the other mask. -/
def cut (ν : ℕ → Prop) : List ℕ → Option (List ℕ × List ℕ)
  | [] => none
  | a :: l => if ν a then (cut (shift ν a) l).map (fun z => (a :: z.1, z.2))
    else some ([a], l)

variable {μ ν : ℕ → Prop} {l : List ℕ}

lemma legal_mono (imp : ∀ x, μ x → ν x) (h : Legal μ l) : Legal ν l := by
  induction l generalizing μ ν with
  | nil => trivial
  | cons x l ih => exact ⟨h.1,imp _ h.2.1,ih (fun w => imp (x+w)) h.2.2⟩

lemma legal_append (μ : ℕ → Prop) (a b : List ℕ) :
    Legal μ (a ++ b) ↔ Legal μ a ∧ Legal (shift μ a.sum) b := by
  induction a generalizing μ with
  | nil => simp [Legal, show shift μ 0 = μ by funext w; simp [shift]]
  | cons x a ih =>
    have e : shift (shift μ x) a.sum = shift μ (x+a.sum) := by funext w; simp [shift, add_assoc]
    simp only [List.cons_append, Legal, ih, List.sum_cons, e, and_assoc]

lemma cut_legal (h : Legal μ l) : cut μ l = none := by
  induction l generalizing μ with
  | nil => rfl
  | cons x l ih => simp only [cut, ite_eq_left h.2.1, ih h.2.2, Option.map_none]

lemma cut_spec (h : Legal μ l) (ν : ℕ → Prop) :
    (cut ν l = none ∧ Legal (fun w => μ w ∧ ν w) l ∧ Legal ν l) ∨
    ∃ a b, l = a ++ b ∧ 0 < a.sum ∧ μ a.sum ∧ ¬ ν a.sum ∧
      ∀ c, cut ν (a ++ c) = some (a,c) := by
  induction l generalizing μ ν with
  | nil => exact Or.inl ⟨rfl, trivial, trivial⟩
  | cons x l ih =>
    obtain ⟨hx, hm, hl⟩ := h
    by_cases hv : ν x
    · rcases ih hl (shift ν x) with ⟨he,hc,hn⟩ | ⟨a,b,rfl,ha,hma,hna,e⟩
      · exact Or.inl ⟨by simp [cut, hv, he], ⟨hx, ⟨hm,hv⟩,hc⟩, hx,hv,hn⟩
      · refine Or.inr ⟨x :: a,b,rfl,by rw [List.sum_cons]; omega,by simpa [shift] using hma,
          by simpa [shift] using hna,?_⟩
        intro c
        simp only [List.cons_append, cut, ite_eq_left hv, e, Option.map_some]
    · exact Or.inr ⟨[x],l,rfl,by simpa using hx,by simpa using hm,by simpa using hv,
        fun c => by simp [cut, hv]⟩

/-- The exchange of `lem:exchange`. Only the second branch intersects the masks. -/
def go : ℕ → (ℕ → Prop) → (ℕ → Prop) → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, _, a, b => (a,b)
  | k+1, L, H, a, b =>
    match cut H a with
    | some (u,x) => let z := go k (shift L u.sum) H x b; (z.1, u ++ z.2)
    | none => match cut L b with
      | some (v,y) => let z := go k (fun w => L w ∧ H w) (shift H v.sum) a y; (v ++ z.1,z.2)
      | none => (a,b)

/-- Simultaneous legality, reversibility, inventory and component invariants. -/
theorem go_spec {A L H : Finset ℕ} {t : ℕ} (hcp : HCP A L H t) (k : ℕ)
    {p q : ℕ} {a b : List ℕ} (ha : Legal μ a) (hb : Legal ν b)
    (hk : a.sum + b.sum ≤ k) (ht : p + q + a.sum + b.sum = t)
    (hm : Tied A L H (p + q) μ) (hn : Tied A L H (p + q) ν)
    (hp : Reach A (p + q) 0 p) (hq : Reach A (p + q) 0 q) :
    let z := go k μ ν a b
    Legal ν z.1 ∧ Legal μ z.2 ∧ go k μ ν z.2 z.1 = (b,a) ∧
      (z.1 : Multiset ℕ) + z.2 = (a : Multiset ℕ) + b ∧ Reach A t (p+a.sum) (q+z.1.sum) := by
  induction k generalizing p q μ ν a b with
  | zero =>
    have hz : ∀ {f : ℕ → Prop} {x : List ℕ}, Legal f x → x.sum = 0 → x = [] := by
      rintro f (_|⟨x,l⟩) h he
      · rfl
      · simp only [Legal] at h; simp only [List.sum_cons] at he; omega
    obtain rfl := hz ha (by omega)
    obtain rfl := hz hb (by omega)
    simp only [List.sum_nil, add_zero] at ht ⊢
    subst t
    exact ⟨trivial,trivial,rfl,rfl,reach_trans (reach_symm hp) hq⟩
  | succ k ih =>
    rcases cut_spec ha ν with ⟨ea,hc,ha'⟩ | ⟨u,x,rfl,hu,hmu,hnu,eu⟩
    · rcases cut_spec hb μ with ⟨eb,_,hb'⟩ | ⟨v,y,rfl,hv,hnv,hmv,ev⟩
      · simp only [go, ea, eb, cut_legal ha, cut_legal hb]
        exact ⟨ha',hb',trivial,trivial,reach_shift (Finset.Subset.refl _) (by omega)
          (by omega) (by omega) (reach_trans (reach_symm hp) hq) (by omega)⟩
      · rw [List.sum_append] at hk ht
        obtain ⟨hl,hr⟩ := (legal_append _ _ _).mp hb
        have h := tied_forbid_reach hcp hm hn hv (by omega) (fun e => hmv (e.mpr hnv))
        have e : p + (q + v.sum) = p + q + v.sum := by omega
        obtain ⟨hc1,hc2,hi,hmul,hrc⟩ := ih hc hr (by omega) (p := p) (q := q + v.sum)
          (by omega) (by rw [e]; exact tied_mono (tied_inter hm hn) (by omega))
          (by rw [e]; exact tied_shift hn h)
          (by rw [e]; exact reach_mono (Finset.Subset.refl _) (by omega) hp)
          (by rw [e]; exact reach_translate hq h)
        have e2 := cut_legal (legal_mono (ν := ν) (fun _ h => h.2) hc2)
        simp only [go, ea, ev, e2, hi, List.sum_append, ← Multiset.coe_add]
        refine ⟨(legal_append _ _ _).mpr ⟨hl,hc1⟩, legal_mono (fun _ h => h.1) hc2, trivial, ?_,
          by simpa [add_assoc] using hrc⟩
        rw [add_assoc, hmul]; ac_rfl
    · rw [List.sum_append] at hk ht
      obtain ⟨hl,hr⟩ := (legal_append _ _ _).mp ha
      have h := tied_forbid_reach hcp hm hn hu (by omega) (fun e => hnu (e.mp hmu))
      have e : p + u.sum + q = p + q + u.sum := by omega
      obtain ⟨hc1,hc2,hi,hmul,hrc⟩ := ih hr hb (by omega) (p := p + u.sum) (q := q)
        (by omega) (by rw [e]; exact tied_shift hm h) (by rw [e]; exact tied_mono hn (by omega))
        (by rw [e]; exact reach_translate hp h)
        (by rw [e]; exact reach_mono (Finset.Subset.refl _) (by omega) hq)
      simp only [go, eu, hi, List.sum_append, ← Multiset.coe_add]
      refine ⟨hc1,(legal_append _ _ _).mpr ⟨hl,hc2⟩,trivial,?_,by simpa [add_assoc] using hrc⟩
      rw [← add_assoc, add_comm _ (u : Multiset ℕ), add_assoc, hmul, add_assoc]

/-- Two prefix lists of prescribed combined multiset, with equal parts unnamed. -/
abbrev Pairs (P Q : Finset ℕ) (M : Multiset ℕ) :=
  {z : List ℕ × List ℕ // Legal (· ∈ P) z.1 ∧ Legal (· ∈ Q) z.2 ∧ (z.1 : Multiset ℕ) + z.2 = M}

variable {P Q : Finset ℕ} {M : Multiset ℕ}

lemma start_spec (x : Pairs P Q M) :
    let z := go M.sum (· ∈ P) (· ∈ Q) x.val.1 x.val.2
    Legal (· ∈ Q) z.1 ∧ Legal (· ∈ P) z.2 ∧
      go M.sum (· ∈ P) (· ∈ Q) z.2 z.1 = (x.val.2,x.val.1) ∧
      (z.1 : Multiset ℕ) + z.2 = M ∧ finest P Q M.sum x.val.1.sum z.1.sum := by
  have e : x.val.1.sum + x.val.2.sum = M.sum := by
    simpa using congrArg Multiset.sum x.property.2.2
  have h := go_spec (hcp_births P Q M.sum) M.sum x.property.1 x.property.2.1 e.le
    (p := 0) (q := 0) (by simpa using e)
    ⟨{0}, ∅, Or.inl (by simp), fun o ho => by
      rw [Finset.mem_singleton.1 ho]; exact Relation.ReflTransGen.refl, by simp, by simp⟩
    ⟨∅, {0}, Or.inr (by simp), by simp, fun o ho => by
      rw [Finset.mem_singleton.1 ho]; exact Relation.ReflTransGen.refl, by simp⟩
    Relation.ReflTransGen.refl Relation.ReflTransGen.refl
  simpa only [finest, x.property.2.2, zero_add] using h

def forward (x : Pairs P Q M) : Pairs Q P M :=
  ⟨go M.sum (· ∈ P) (· ∈ Q) x.val.1 x.val.2, (start_spec x).1, (start_spec x).2.1,
    (start_spec x).2.2.2.1⟩

def arms (x : Pairs P Q M) : Pairs Q P M :=
  ⟨x.val.swap, x.property.2.1, x.property.1, (add_comm _ _).trans x.property.2.2⟩

/-- `lem:exchange`, including the inverse with the second arm tested first. -/
def exchange (P Q : Finset ℕ) (M : Multiset ℕ) : Pairs P Q M ≃ Pairs Q P M where
  toFun := forward
  invFun x := arms (forward (arms x))
  left_inv x := Subtype.ext (congrArg Prod.swap (start_spec x).2.2.1)
  right_inv x := Subtype.ext (start_spec (arms x)).2.2.1

theorem exchange_component (x : Pairs P Q M) :
    finest P Q M.sum x.val.1.sum ((exchange P Q M x).val.1.sum) :=
  (start_spec x).2.2.2.2

end
end SkewRibbonCuts.Exchange
