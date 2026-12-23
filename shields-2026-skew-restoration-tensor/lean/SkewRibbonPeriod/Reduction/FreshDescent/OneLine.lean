-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/OneLine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/OneLine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/OneLine.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.LineShape
import SkewRibbonPeriod.LocalGluing
import SkewRibbonPeriod.Reduction.FreshDescent.Descent
import SkewRibbonPeriod.Reduction.FreshDescent.ChainDefs

/-!
# The descent when one displayed native is a line

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`), second paragraph: a line native transports to the other
parent; coprime periods would make the other native a line, so the gcd `g` exceeds one; the gcd
chart has a line inner; stripping it gives Schur-equal quotient parents with coprime quotient
periods, one quotient native a line, and then both are lines in the same axis by the same-parent
coprime theorem after line transport.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem isRow_of_translate_subset {X S : Diagram} {u : ℤ × ℤ} (h : translate u X ⊆ S)
    (hS : IsRowDiagram S) : IsRowDiagram X := by
  obtain ⟨r, hr⟩ := hS
  refine ⟨r - u.1, fun x hx => ?_⟩
  have hm : x + u ∈ translate u X := mem_translate.mpr (by simpa using hx)
  have := hr _ (h hm)
  simp only [Prod.fst_add] at this
  omega

theorem isCol_of_translate_subset {X S : Diagram} {u : ℤ × ℤ} (h : translate u X ⊆ S)
    (hS : IsColumnDiagram S) : IsColumnDiagram X := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c - u.2, fun x hx => ?_⟩
  have hm : x + u ∈ translate u X := mem_translate.mpr (by simpa using hx)
  have := hc _ (h hm)
  simp only [Prod.snd_add] at this
  omega

theorem translate_origin_subset {ω : MarkedInner} {V : Diagram} (hV : V.Nonempty) {d : ℤ × ℤ}
    (hd : d ∈ V) : translate (ω.origin V d) ω.E ⊆ ω.compose V := by
  intro x hx
  rw [mem_compose hV]
  exact Or.inl ⟨d, hd, hx⟩

/-- The inner of the lower factor of a line composite is a line. -/
theorem inner_line_of_composite {γ : MarkedInner} {E'' V : Diagram} {t : ℤ × ℤ}
    (hV : V.Nonempty) (hEq : E'' = translate t (γ.compose V))
    (hl : IsRowDiagram E'' ∨ IsColumnDiagram E'') : IsRowDiagram γ.E ∨ IsColumnDiagram γ.E := by
  obtain ⟨d, hd⟩ := hV
  have hsub : translate (t + γ.origin V d) γ.E ⊆ E'' := by
    intro x hx
    rw [hEq, mem_translate]
    have := translate_origin_subset ⟨d, hd⟩ (ω := γ) hd
    refine this ?_
    rw [mem_translate] at hx ⊢
    have e : x - t - γ.origin V d = x - (t + γ.origin V d) := by abel
    rw [e]; exact hx
  rcases hl with h | h
  · exact Or.inl (isRow_of_translate_subset hsub h)
  · exact Or.inr (isCol_of_translate_subset hsub h)

theorem natAbs_eq_toNat' {a : ℤ} (ha : 0 < a) : a.natAbs = a.toNat := by
  have h1 := Int.natAbs_of_nonneg ha.le
  have h2 := Int.toNat_of_nonneg ha.le
  exact_mod_cast h1.trans h2.symm

theorem int_gcd_eq {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    Int.gcd a b = Nat.gcd a.toNat b.toNat := by
  unfold Int.gcd; rw [natAbs_eq_toNat' ha, natAbs_eq_toNat' hb]

theorem card_quotient_lt {γ : MarkedInner} {A H : Diagram} {t : ℤ × ℤ} (hγ : γ.IsLegal)
    (hE2 : 2 ≤ γ.E.card) (hA : IsConnectedSkew A) (hA2 : 2 ≤ A.card)
    (hH : H = translate t (γ.compose A)) : A.card < H.card := by
  have hpl : (⟨A, γ⟩ : Chart).IsProperLegal := ⟨hA, hA2, hE2, hγ⟩
  have := hpl.outer_card_lt
  change A.card < (γ.compose A).card at this
  rw [hH, SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)]
  exact this

/-- **The one-line branch, with its chain.**  The line native of `χ` transports to a chart `χ₂`
of `H`; the gcd chart has a line inner, stripping it is one recorded step, and the quotient natives
are lines in a common axis. -/
theorem oneLine_left_chain {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχF : χ.IsChartOf F) (hχ' : χ'.IsProperLegal)
    (hχ'H : χ'.IsChartOf H) (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hnd1 : ¬ χ.period ∣ χ'.period) (hnd2 : ¬ χ'.period ∣ χ.period)
    (hl : IsLine χ.ω.E) (hax : ¬ CommonAxis χ.ω.E χ'.ω.E) :
    ∃ g, DescentChain F H χ χ' g ∧ TerminalAt n g F H χ χ' := by
  have hHc := connected_of_isChartOf hχ' hχ'H
  have hschur : cellSchur H = cellSchur χ.parent := by
    obtain ⟨s', hs'⟩ := hχF
    rw [← hs, hs', cellSchur_translate]
  obtain ⟨χ2, h2p, h2ω, h2D, h2H⟩ := hχ.exists_chart_of_line hl hHc.1 hschur
  have hp2 : χ2.period = χ.period := by
    change χ2.ω.period = χ.ω.period; rw [h2ω]
  have hp : 0 < χ.period := hχ.2.2.2.period_pos
  have hq : 0 < χ'.period := hχ'.2.2.2.period_pos
  have hnn1 : ¬ χ.period.toNat ∣ χ'.period.toNat := fun h => hnd1 ((dvd_iff_toNat hp hq).2 h)
  have hnn2 : ¬ χ'.period.toNat ∣ χ.period.toNat := fun h => hnd2 ((dvd_iff_toNat hq hp).2 h)
  have hlg := local_gluing h2p hχ' h2H hχ'H
  have e2 : χ2.period.toNat = χ.period.toNat := by rw [hp2]
  have hl2 : IsRowDiagram χ2.ω.E ∨ IsColumnDiagram χ2.ω.E := by rw [h2ω]; exact hl
  by_cases hg1 : Nat.gcd χ.period.toNat χ'.period.toNat = 1
  · exfalso
    have hcop : Int.gcd χ2.period χ'.period = 1 := by
      rw [int_gcd_eq (by rw [hp2]; exact hp) hq, e2]; exact hg1
    obtain ⟨-, -, hlines⟩ := hlg.2.2.2 hcop
    apply hax
    rw [h2ω] at hlines
    exact hlines
  · set g := Nat.gcd χ.period.toNat χ'.period.toNat with hgdef
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg : 1 < g := by omega
    obtain ⟨γ, hγp, hγH, hγper⟩ := hlg.2.2.1 (by rw [e2]; exact hnn1) (by rw [e2]; exact hnn2)
      (by rw [e2]; exact hg)
    have hγg : γ.period = (g : ℤ) := by rw [hγper, e2]
    have hgp : g ∣ χ.period.toNat := Nat.gcd_dvd_left _ _
    have hgq : g ∣ χ'.period.toNat := Nat.gcd_dvd_right _ _
    have hgp' : γ.period ∣ χ2.period := by
      rw [hγg, hp2]; exact (dvd_iff_toNat (by omega) hp).2 (by simpa using hgp)
    have hgq' : γ.period ∣ χ'.period := by
      rw [hγg]; exact (dvd_iff_toNat (by omega) hq).2 (by simpa using hgq)
    have hltp : γ.period < χ2.period := by
      rw [hγg, hp2]
      refine lt_of_le_of_ne (Int.le_of_dvd hp (by rw [← hp2, ← hγg]; exact hgp')) ?_
      intro h
      apply hnn1
      have : χ.period.toNat = g := by omega
      rw [this]; exact hgq
    have hltq : γ.period < χ'.period := by
      rw [hγg]
      refine lt_of_le_of_ne (Int.le_of_dvd hq (by rw [← hγg]; exact hgq')) ?_
      intro h
      apply hnn2
      have : χ'.period.toNat = g := by omega
      rw [this]; exact hgp
    obtain ⟨χ₁, t₁, h₁p, h₁per, h₁D, h₁F, ⟨t', hE⟩, hw₁⟩ :=
      strip_fresh_width hγp h2p hγH h2H hltp hgp'
    obtain ⟨χ₁', t₂, h₁'p, h₁'per, h₁'D, h₁'F, ⟨t'', hE'⟩, hw₁'⟩ :=
      strip_fresh_width hγp hχ' hγH hχ'H hltq hgq'
    have hA := connected_of_chart_parent h₁p
    have hA' := connected_of_chart_parent h₁'p
    have hV : χ₁.ω.E.Nonempty := h₁p.2.2.2.1.1.2.1
    have hγl := inner_line_of_composite hV hE hl2
    have hγ2 := hγp.2.2.1
    have hVl : IsLine χ₁.ω.E :=
      quotient_native_line hγp.2.2.2 hγ2 hγl hl2 hV hE
    have hsA : cellSchur χ₁.parent = cellSchur χ₁'.parent :=
      quotient_functions_eq hγp.2.2.2 hA hA' (Or.inl h₁F) (Or.inl h₁'F) rfl
    -- coprime quotient periods
    have c1 : 0 < χ₁.period := h₁p.2.2.2.period_pos
    have c1' : 0 < χ₁'.period := h₁'p.2.2.2.period_pos
    have hP : χ₁.period.toNat * g = χ.period.toNat := by
      have h : ((χ₁.period.toNat * g : ℕ) : ℤ) = ((χ.period.toNat : ℕ) : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg c1.le, Int.toNat_of_nonneg hp.le, ← hγg, ← hp2]
        exact h₁per
      exact_mod_cast h
    have hQ : χ₁'.period.toNat * g = χ'.period.toNat := by
      have h : ((χ₁'.period.toNat * g : ℕ) : ℤ) = ((χ'.period.toNat : ℕ) : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg c1'.le, Int.toNat_of_nonneg hq.le, ← hγg]
        exact h₁'per
      exact_mod_cast h
    have hcop2 : Nat.gcd χ₁.period.toNat χ₁'.period.toNat = 1 := by
      have : Nat.gcd (χ₁.period.toNat * g) (χ₁'.period.toNat * g) = g := by
        rw [hP, hQ]
      rw [Nat.gcd_mul_right] at this
      have h1 : Nat.gcd χ₁.period.toNat χ₁'.period.toNat * g = 1 * g := by rw [this, one_mul]
      exact Nat.eq_of_mul_eq_mul_right hgpos h1
    -- line transport to the second quotient parent, then coprime gluing
    have hsch : cellSchur χ₁'.parent = cellSchur χ₁.parent := hsA.symm
    obtain ⟨χ₃, h3p, h3ω, -, h3F⟩ :=
      h₁p.exists_chart_of_line hVl (connected_of_chart_parent h₁'p).1 hsch
    have hp3 : χ₃.period = χ₁.period := by
      change χ₃.ω.period = χ₁.ω.period; rw [h3ω]
    have hcop3 : Int.gcd χ₃.period χ₁'.period = 1 := by
      rw [hp3, int_gcd_eq c1 c1']; exact hcop2
    have hl3 : IsRowDiagram χ₃.ω.E ∨ IsColumnDiagram χ₃.ω.E := by rw [h3ω]; exact hVl
    have hF3 : χ₁'.IsChartOf χ₁'.parent := ⟨0, SkewGluing.translate_zero.symm⟩
    obtain ⟨-, -, hlines⟩ := (local_gluing h3p h₁'p h3F hF3).2.2.2 hcop3
    have hax1 : CommonAxis χ₁.ω.E χ₁'.ω.E := by rw [← h3ω]; exact hlines
    have hHF : H.card = F.card :=
      card_eq_of_cellSchur_eq (connected_of_isChartOf hχ hχF) hHc.1 hs.symm
    have hcard : χ₁.parent.card < n := by
      have := card_quotient_lt hγp.2.2.2 hγ2 hA (le_trans h₁p.2.2.1 (card_le_compose h₁p.1.2.1)) h₁F
      omega
    have hcardA : χ₁'.parent.card = χ₁.parent.card :=
      card_eq_of_cellSchur_eq hA hA'.1 hsA.symm
    have hT : TerminalAt n g F H χ χ' := by
      refine ⟨χ₁.period.toNat, χ₁'.period.toNat, χ₁.parent, χ₁'.parent, χ₁, χ₁', hgpos, ?_, ?_,
        h₁p, h₁'p, ⟨0, SkewGluing.translate_zero.symm⟩, ⟨0, SkewGluing.translate_zero.symm⟩, ?_,
        ?_, hax1, ?_, h₁'D.toFn, hsA, hcard.le, by omega, fun h1 => absurd h1 (by omega)⟩
      · rw [hP]; exact (Int.toNat_of_nonneg hp.le).symm
      · rw [hQ]; exact (Int.toNat_of_nonneg hq.le).symm
      · exact (Int.toNat_of_nonneg c1.le).symm
      · exact (Int.toNat_of_nonneg c1'.le).symm
      · exact (SameFnUpToAT.trans (Or.inl h2D) h₁D.toFn)
    have hstep : DescentStep H H χ2 χ' γ.ω γ.ω g χ₁ χ₁' :=
      ⟨hg, hγg, hγp.2.2.2, hγp.2.2.2, Or.inl rfl, h₁p, h₁'p, h₁per, h₁'per, h₁D, h₁'D, ⟨t₁, h₁F⟩,
        ⟨t₂, h₁'F⟩, ⟨t', hE⟩, ⟨t'', hE'⟩, hsA, hw₁, hw₁'⟩
    have hend : DescentChain χ₁.parent χ₁'.parent χ₁ χ₁' 1 :=
      .terminal h₁p ⟨0, SkewGluing.translate_zero.symm⟩ h₁'p ⟨0, SkewGluing.translate_zero.symm⟩
        hsA hax1
    have hch := DescentChain.transport (F := F) ⟨hl, h2p, h2ω, h2D, h2H⟩ (.step hstep hend)
    rw [Nat.mul_one] at hch
    exact ⟨g, hch, hT⟩

theorem oneLine_left {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχF : χ.IsChartOf F) (hχ' : χ'.IsProperLegal)
    (hχ'H : χ'.IsChartOf H) (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hnd1 : ¬ χ.period ∣ χ'.period) (hnd2 : ¬ χ'.period ∣ χ.period)
    (hl : IsLine χ.ω.E) (hax : ¬ CommonAxis χ.ω.E χ'.ω.E) : TerminalLine n F H χ χ' := by
  obtain ⟨g, -, hT⟩ := oneLine_left_chain hχ hχF hχ' hχ'H hs hn hnd1 hnd2 hl hax
  exact hT.toLine

theorem TerminalLine.symm {n : ℕ} {F H : Diagram} {χ χ' : Chart} (h : TerminalLine n H F χ' χ) :
    TerminalLine n F H χ χ' := by
  obtain ⟨g, P, Q, Ft, Ht, χt, χt', hg, hP, hQ, ht, ht', htF, htH, hPt, hQt, hl, hD, hD',
    hs, hF, hH, hg1⟩ := h.stripped
  exact ⟨⟨g, Q, P, Ht, Ft, χt', χt, hg, hQ, hP, ht', ht, htH, htF, hQt, hPt, hl.symm, hD', hD,
    hs.symm, hH, hF, fun h => by obtain ⟨a, b, c, d⟩ := hg1 h; exact ⟨b, a, d, c⟩⟩⟩

/-- **`lem:fresh-descent`, the branch with exactly one line native, with its chain.** -/
theorem freshDescentOneLine_chain {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχF : χ.IsChartOf F) (hχ' : χ'.IsProperLegal)
    (hχ'H : χ'.IsChartOf H) (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hnd1 : ¬ χ.period ∣ χ'.period) (hnd2 : ¬ χ'.period ∣ χ.period)
    (hline : IsLine χ.ω.E ∨ IsLine χ'.ω.E) (hax : ¬ CommonAxis χ.ω.E χ'.ω.E) :
    ∃ g, DescentChain F H χ χ' g ∧ TerminalAt n g F H χ χ' := by
  rcases hline with hl | hl
  · exact oneLine_left_chain hχ hχF hχ' hχ'H hs hn hnd1 hnd2 hl hax
  · have hHF : H.card = F.card :=
      card_eq_of_cellSchur_eq (connected_of_isChartOf hχ hχF)
        (connected_of_isChartOf hχ' hχ'H).1 hs.symm
    obtain ⟨g, hch, hT⟩ := oneLine_left_chain (n := n) hχ' hχ'H hχ hχF hs.symm (by omega) hnd2
      hnd1 hl (fun h => hax h.symm)
    exact ⟨g, hch.symm, hT.symm⟩

/-- **`lem:fresh-descent`, the branch with exactly one line native.** -/
theorem freshDescentOneLine : FreshDescentOneLine := by
  intro n hJ F H χ χ' hχ hχF hχ' hχ'H hs hn hFF hnd1 hnd2 hline hax
  rcases hline with hl | hl
  · exact oneLine_left hχ hχF hχ' hχ'H hs hn hnd1 hnd2 hl hax
  · have hHF : H.card = F.card :=
      card_eq_of_cellSchur_eq (connected_of_isChartOf hχ hχF)
        (connected_of_isChartOf hχ' hχ'H).1 hs.symm
    exact (oneLine_left hχ' hχ'H hχ hχF hs.symm (by omega) hnd2 hnd1 hl
      (fun h => hax h.symm)).symm

/-- **`lem:fresh-descent`.** -/
theorem fresh_descent : FreshDescent := fresh_descent_of_oneLine freshDescentOneLine

end SkewRibbonPeriod
