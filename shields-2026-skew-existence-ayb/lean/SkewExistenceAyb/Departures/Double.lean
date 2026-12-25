/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.TransferTheorem
import SkewExistenceAyb.Departures.CoequalInstance
import SkewExistenceAyb.Cited.Discharge
import SkewExistenceAyb.Cited.Unconditional

/-!
# The symmetric pure double

The second assertion of `lem:complementary-sites`: under `E_{<N}`, a positive test gives a
symmetric pure double containing the pair of vacancies, with the signed list stationary outside
the double and zero on it.

**Differs from the paper's route.**  The turned comparison is excluded and the descent to shorter
pairs is run for any coequal pair of the two installations, not only one satisfying the test.
The stationarity of the signed list outside the double is read off the words and their
reflection.
-/

namespace SkewExistenceAyb

open Finset SkewGluing SkewRestorationClock SkewRestorationClock.Words

variable {N : ℕ} {E : Diagram} {S : Finset (Fin (N + 1))} {Y : Fin (N + 1) → ℤ}
  {j : Fin (N + 1)}

/-- **A symmetric pure double containing the pair** `j`, `N - j`, for the pure word `E`: a pitch
`g` and a phase `φ` carrying both vacancies, off which both supports of `E` are constant on the
visits, with the signed list `Y` zero on the phase `φ` and stationary on the others. -/
def SymmetricDouble (E : Diagram) (N : ℕ) (Y : Fin (N + 1) → ℤ) (j : Fin (N + 1)) : Prop :=
  ∃ g φ : ℕ, 2 ≤ g ∧ g ≤ N / 2 ∧ φ < g ∧ j.val % g = φ ∧ j.rev.val % g = φ
    ∧ (∀ i i', i ≤ N → i' ≤ N → i % g = i' % g → i % g ≠ φ →
        (i ∈ boundaryX E ↔ i' ∈ boundaryX E) ∧ (i ∈ boundaryY E ↔ i' ∈ boundaryY E))
    ∧ (∀ i i' : Fin (N + 1), i.val % g = i'.val % g → i.val % g ≠ φ → Y i = Y i')
    ∧ ∀ i : Fin (N + 1), i.val % g = φ → Y i = 0

/-- Two charts of a coequal pair on one inner give coequal outer words: the samples of the two
words on the phase of the double. -/
theorem exists_sampled {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hFN : span F = N) (hGN : span G = N) (hs : cellSchur F = cellSchur G) {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (chF : χ.IsChartOf F)
    (chG : χ'.IsChartOf G) {f M w φ : ℕ} (hf : χ.period = f) (f2 : 2 ≤ f) (M2 : 2 ≤ M)
    (wf : w < f) (hN : N = M * f + w) (hw : w = N % f)
    (vF : diagramVariesSet F f = {(Label.X, φ), (Label.Y, φ)})
    (vG : diagramVariesSet G f = {(Label.X, φ), (Label.Y, φ)}) :
    ∃ DF DG : Diagram, IsConnectedSkew DF ∧ IsConnectedSkew DG ∧ span DF = M ∧ span DG = M
      ∧ cellSchur DF = cellSchur DG
      ∧ (∀ m ≤ M, wordX DF m = wordX F (m * f + φ) ∧ wordY DF m = wordY F (m * f + φ))
      ∧ ∀ m ≤ M, wordX DG m = wordX G (m * f + φ) ∧ wordY DG m = wordY G (m * f + φ) := by
  have hf' : χ'.period = f := by
    unfold Chart.period at hf ⊢
    rw [hω]
    exact hf
  have wid : χ.ω.width = w := by
    rw [hχ.width_eq_span_mod chF, hFN, hw]
    exact congrArg _ (show χ.ω.period.toNat = f by
      have e : χ.ω.period = (f : ℤ) := hf
      rw [e, Int.toNat_natCast])
  have wid' : χ'.ω.width = w := by rw [hω]; exact wid
  have card : ({(Label.X, φ), (Label.Y, φ)} : Finset (Label × ℕ)).card ≤ 2 := card_le_two
  have co := Cited.cellSchur_outer_eq hχ hχ' hω chF chG hs
  have sample : ∀ (H : Diagram) (hH : IsConnectedSkew H), span H = N →
      ∀ (ψ : Chart), ψ.IsProperLegal → ψ.ω = χ.ω → ψ.IsChartOf H → ψ.period = f →
      ψ.ω.width = w → diagramVariesSet H f = {(Label.X, φ), (Label.Y, φ)} →
      span ψ.D = M ∧ ∀ m ≤ M,
        (χ.ω.case = .a → wordX ψ.D m = wordX H (m * f + φ)
          ∧ wordY ψ.D m = wordY H (m * f + φ))
        ∧ (χ.ω.case = .b → 1 - wordY ψ.D m = wordX H (m * f + φ)
          ∧ 1 - wordX ψ.D m = wordY H (m * f + φ))
        ∧ (χ.ω.case = .a ∨ χ.ω.case = .b) := by
    intro H hH sH ψ hψ eω ch per wd vH
    have hsp : span H = M * f + w := sH.trans hN
    have vc : (diagramVariesSet H f).card ≤ 2 := vH ▸ card
    obtain ⟨s, t, -, -, -, hset, hports⟩ := chart_phases hH hψ ch per wd f2 M2 wf hsp vc
    have sD : span ψ.D = M := by
      obtain ⟨u, hu⟩ := ch
      exact (chart_facts hH hψ ⟨u, hu⟩ per wd f2 M2 wf hsp).1
    rw [vH, eω] at hset
    have cases : (χ.ω.case = .a ∨ χ.ω.case = .b) ∧ s = φ ∧ t = φ := by
      have mX : (Label.X, φ) ∈ portSlots χ.ω.case s t := by rw [← hset]; simp
      have mY : (Label.Y, φ) ∈ portSlots χ.ω.case s t := by rw [← hset]; simp
      revert mX mY
      cases χ.ω.case <;> simp [portSlots] <;> omega
    obtain ⟨cs, rfl, rfl⟩ := cases
    refine ⟨sD, fun m mM => ?_⟩
    have p := hports m mM
    rw [eω] at p
    refine ⟨fun a => ?_, fun b => ?_, cs⟩
    · rw [a] at p
      exact ⟨p.1.symm, p.2.symm⟩
    · rw [b] at p
      exact ⟨p.1.symm, p.2.symm⟩
  obtain ⟨sD, pF⟩ := sample F hF hFN χ hχ rfl chF hf wid vF
  obtain ⟨sD', pG⟩ := sample G hG hGN χ' hχ' hω chG hf' wid' vG
  have hD := hχ.1
  have hD' := hχ'.1
  rcases (pF 0 (Nat.zero_le _)).2.2 with a | b
  · exact ⟨χ.D, χ'.D, hD, hD', sD, sD', co, fun m mM => (pF m mM).1 a,
      fun m mM => (pG m mM).1 a⟩
  · refine ⟨antitranspose χ.D, antitranspose χ'.D, isConnectedSkew_antitranspose hD,
      isConnectedSkew_antitranspose hD', span_antitranspose.trans sD,
      span_antitranspose.trans sD', ?_, fun m mM => ?_, fun m mM => ?_⟩
    · rw [cellSchur_antitranspose, cellSchur_antitranspose, co]
    · have h := (pF m mM).2.1 b
      rw [wordX_antitranspose hD (sD.symm ▸ mM), wordY_antitranspose hD (sD.symm ▸ mM)]
      exact h
    · have h := (pG m mM).2.1 b
      rw [wordX_antitranspose hD' (sD'.symm ▸ mM), wordY_antitranspose hD' (sD'.symm ▸ mM)]
      exact h

/-- **The symmetric pure double of a coequal pair of installations** `E + Y_+ + j`,
`E + Y_+ + (N - j)`, under `E_{<N}`. -/
theorem symmetricDouble_of_coequal (N : ℕ) :
    ∀ (E : Diagram) (S : Finset (Fin (N + 1))) (Y : Fin (N + 1) → ℤ) (j : Fin (N + 1)),
      ComplementarySetting E N S Y j → FirstMarkBelow N →
      cellSchur (installed E (insert j.val (level S Y 1)))
        = cellSchur (installed E (insert j.rev.val (level S Y 1))) →
      SymmetricDouble E N Y j := by
  induction N using Nat.strong_induction_on with
  | _ N IH => ?_
  intro E S Y j h hF hs
  have hE := h.conn
  set t := j.rev with ht
  have rv : ∀ k : Fin (N + 1), k.rev.val = N - k.val := fun k => by rw [Fin.val_rev]; omega
  have le : ∀ k : Fin (N + 1), k.val ≤ N := fun k => Nat.lt_succ_iff.1 k.isLt
  have tv : t.val = N - j.val := rv j
  have XY : ∀ k ≤ N, k ∈ boundaryX E ↔ N - k ∈ boundaryY E := h.symm
  have pure : ∀ k, k ∈ boundaryX E → k ∉ boundaryY E := fun k a b =>
    disjoint_left.1 h.pure b a
  set K := level S Y 1 with hK
  have mK : ∀ k : Fin (N + 1), k.val ∈ K ↔ Y k = 1 := by
    intro k
    rw [hK, mem_level]
    constructor
    · rintro ⟨a, -, e, ev⟩
      rwa [← Fin.ext ev]
    · exact fun e => ⟨k, h.support k (e ▸ one_ne_zero), e, rfl⟩
  have Kle : ∀ k ∈ K, k ≤ N := by
    intro k hk
    obtain ⟨a, -, -, rfl⟩ := mem_level.1 hk
    exact le a
  have neutral : ∀ k : Fin (N + 1), k ∈ S → k.val ∉ boundaryY E ∧ k.val ∉ boundaryX E :=
    fun k hk => (h.neutral k).1 hk
  have jn := neutral j h.mem
  have tn : t.val ∉ boundaryY E ∧ t.val ∉ boundaryX E := by
    refine ⟨fun c => jn.2 ?_, fun c => jn.1 ?_⟩
    · rw [tv] at c
      exact (XY _ (le j)).2 c
    · rw [tv] at c
      have := (XY _ (Nat.sub_le _ _)).1 c
      rwa [Nat.sub_sub_self (le j)] at this
  have Yj : Y j = 0 := h.outside
  have Yt : Y t = 0 := by rw [ht, h.odd, Yj, neg_zero]
  have jt : j.val ≠ t.val := fun e => h.distinct (Fin.ext e)
  have jK : j.val ∉ K := fun c => by
    rw [mK, Yj] at c
    exact zero_ne_one c
  have tK : t.val ∉ K := fun c => by
    rw [mK, Yt] at c
    exact zero_ne_one c
  -- the two installations
  have neut : ∀ v : Fin (N + 1), v.val ∉ boundaryY E → v.val ∉ boundaryX E →
      Neutral E (insert v.val K) := by
    intro v vY vX k hk
    rcases mem_insert.1 hk with rfl | hk
    · exact ⟨h.span_eq.symm ▸ le v, vY, vX⟩
    · exact neutral_level h.span_eq h.neutral Y 1 k hk
  have nF := neut j jn.1 jn.2
  have nG := neut t tn.1 tn.2
  set F := installed E (insert j.val K) with hFd
  set G := installed E (insert t.val K) with hGd
  have cF : IsConnectedSkew F := isConnectedSkew_installed hE nF
  have cG : IsConnectedSkew G := isConnectedSkew_installed hE nG
  have sF : span F = N := (span_installed hE nF).trans h.span_eq
  have sG : span G = N := (span_installed hE nG).trans h.span_eq
  have FX : ∀ k, k ∈ boundaryX F ↔ k ∈ boundaryX E ∨ k = j.val ∨ k ∈ K := fun k => by
    rw [hFd, mem_boundaryX_installed hE nF, mem_insert]
  have FY : ∀ k, k ∈ boundaryY F ↔ k ∈ boundaryY E ∨ k = j.val ∨ k ∈ K := fun k => by
    rw [hFd, mem_boundaryY_installed hE nF, mem_insert]
  have GX : ∀ k, k ∈ boundaryX G ↔ k ∈ boundaryX E ∨ k = t.val ∨ k ∈ K := fun k => by
    rw [hGd, mem_boundaryX_installed hE nG, mem_insert]
  have GY : ∀ k, k ∈ boundaryY G ↔ k ∈ boundaryY E ∨ k = t.val ∨ k ∈ K := fun k => by
    rw [hGd, mem_boundaryY_installed hE nG, mem_insert]
  -- a position of `Y_+`
  obtain ⟨q, hq⟩ : ∃ q : Fin (N + 1), Y q = 1 := by
    obtain ⟨k, hk⟩ := h.nonempty
    rcases h.signed k with c | c | c
    · exact absurd c hk
    · exact ⟨k, c⟩
    · exact ⟨k.rev, by rw [h.odd, c, neg_neg]⟩
  have qK : q.val ∈ K := (mK q).2 hq
  have qn := neutral q (h.support q (hq ▸ one_ne_zero))
  -- words and supports
  have bit : ∀ (H : Diagram), IsConnectedSkew H → span H = N → ∀ k ≤ N,
      (wordX H k = 0 ∨ wordX H k = 1) ∧ (wordY H k = 0 ∨ wordY H k = 1) := fun H hH sH k hk =>
    (closedWord_wordX_wordY hH).binary_le (sH.symm ▸ hk)
  have wX : ∀ (H : Diagram), span H = N → ∀ k ≤ N, (wordX H k = 1 ↔ k ∈ boundaryX H) :=
    fun H sH k hk => by
      rw [mem_boundaryX_iff, sH]
      exact ⟨fun a => ⟨hk, a⟩, And.right⟩
  have wY : ∀ (H : Diagram), span H = N → ∀ k ≤ N, (wordY H k = 1 ↔ k ∈ boundaryY H) :=
    fun H sH k hk => by
      rw [mem_boundaryY_iff, sH]
      exact ⟨fun a => ⟨hk, a⟩, And.right⟩
  have sameX : ∀ (H H' : Diagram), IsConnectedSkew H → IsConnectedSkew H' → span H = N →
      span H' = N → ∀ k ≤ N, (k ∈ boundaryX H ↔ k ∈ boundaryX H') → wordX H k = wordX H' k := by
    intro H H' a b c d k hk e
    rw [← wX H c k hk, ← wX H' d k hk] at e
    have := (bit H a c k hk).1
    have := (bit H' b d k hk).1
    omega
  have sameY : ∀ (H H' : Diagram), IsConnectedSkew H → IsConnectedSkew H' → span H = N →
      span H' = N → ∀ k ≤ N, (k ∈ boundaryY H ↔ k ∈ boundaryY H') → wordY H k = wordY H' k := by
    intro H H' a b c d k hk e
    rw [← wY H c k hk, ← wY H' d k hk] at e
    have := (bit H a c k hk).2
    have := (bit H' b d k hk).2
    omega
  -- the pair is not literal and not a turn pair
  have tr : ∀ (A : Diagram), IsConnectedSkew A → ∀ (v : ℤ × ℤ) (k : ℕ),
      (k ∈ boundaryX (translate v A) ↔ k ∈ boundaryX A)
        ∧ (k ∈ boundaryY (translate v A) ↔ k ∈ boundaryY A) := by
    intro A hA v k
    rw [mem_boundaryX_iff, mem_boundaryX_iff, mem_boundaryY_iff, mem_boundaryY_iff,
      span_translate]
    refine ⟨and_congr_right fun hk => ?_, and_congr_right fun hk => ?_⟩
    · rw [wordX_translate hA v hk]
    · rw [wordY_translate hA v hk]
  have trans : ∀ (A B : Diagram), IsConnectedSkew A → IsConnectedSkew B → IsTranslate A B →
      ∀ k, (k ∈ boundaryX A ↔ k ∈ boundaryX B) := by
    intro A B hA hB e k
    rcases e with ⟨v, e⟩
    rw [e]
    exact (tr A hA v k).1.symm
  have sF' := isConnectedSkew_rotate cF
  have pair : IsNonrotationPair F G := by
    refine ⟨cF, cG, hs, fun e => ?_, fun e => ?_⟩
    · have c := (trans F G cF cG e j.val).1 ((FX _).2 (Or.inr (Or.inl rfl)))
      rw [GX] at c
      rcases c with c | c | c
      exacts [jn.2 c, jt c, jK c]
    · have c := (trans _ G sF' cG e q.val).2 ((GX _).2 (Or.inr (Or.inr qK)))
      rw [mem_boundaryX_rotate cF, sF] at c
      obtain ⟨-, c⟩ := c
      rw [FY] at c
      have qv : N - q.val = q.rev.val := (rv q).symm
      rw [qv] at c
      rcases c with c | c | c
      · refine qn.2 ?_
        rw [← qv] at c
        exact (XY _ (le q)).2 c
      · have : q = t := by
          have e1 : q.rev = j := Fin.ext c
          rw [ht, ← e1, Fin.rev_rev]
        rw [this, Yt] at hq
        exact zero_ne_one hq
      · rw [mK, h.odd, hq] at c
        exact absurd c (by norm_num)
  -- at most two losses
  have loss : (Induction.losses F G).card ≤ 2 := by
    have sub : Induction.losses F G ⊆ {(Label.X, t.val), (Label.Y, j.val)} := by
      rintro ⟨l, i⟩ hv
      rw [Induction.losses, mem_filter, mem_product, mem_range, sF] at hv
      obtain ⟨⟨-, hi⟩, a, b⟩ := hv
      have iN : i ≤ N := Nat.lt_succ_iff.1 hi
      have f1 := bit F cF sF i iN
      have g1 := bit G cG sG i iN
      rw [mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      cases l
      · simp only [SkewRestorationClock.Words.support] at a b
        refine Or.inl ⟨rfl, ?_⟩
        have x1 : i ∈ boundaryX G := (wX G sG i iN).1 (by omega)
        have x2 : i ∉ boundaryX F := fun c => by
          have := (wX F sF i iN).2 c
          omega
        rw [GX] at x1
        rw [FX] at x2
        rcases x1 with c | c | c
        exacts [absurd (Or.inl c) x2, c, absurd (Or.inr (Or.inr c)) x2]
      · simp only [SkewRestorationClock.Words.support] at a b
        refine Or.inr ⟨rfl, ?_⟩
        have x1 : i ∈ boundaryY F := (wY F sF i iN).1 a
        have x2 : i ∉ boundaryY G := fun c => by
          have := (wY G sG i iN).2 c
          omega
        rw [FY] at x1
        rw [GY] at x2
        rcases x1 with c | c | c
        exacts [absurd (Or.inl c) x2, c, absurd (Or.inr (Or.inr c)) x2]
    exact (card_le_card sub).trans card_le_two
  have oc := Cited.losses N hF F G pair sF ⟨G, Or.inl rfl, loss⟩
  have chartF : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F := by
    obtain ⟨B, -, b, -, hb, hbN, tb, -⟩ := oc
    obtain ⟨χ, a, c, -⟩ := tb.exists_chart cF hb hbN
    exact ⟨χ, a, c⟩
  obtain ⟨T, hT, f, TG, f2, fN, temp, -, lag, -, ⟨χ, χ', pχ, pχ', ω, chF, chT, per⟩, -⟩ :=
    Cited.maximal pair sF.le hF chartF
  rw [sF] at fN
  have sT : span T = N := by
    rcases TG with rfl | rfl
    exacts [sG, span_rotate.trans sG]
  have hsT : cellSchur F = cellSchur T := by
    rcases TG with rfl | rfl
    exacts [hs, hs.trans (cellSchur_rotate G).symm]
  -- the pitch and the two positions
  set M := N / f with hM
  set w := N % f with hw
  have wf : w < f := Nat.mod_lt _ (by omega)
  have NM : N = M * f + w := (Nat.div_add_mod' N f).symm
  have M2 : 2 ≤ M := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have ff : 2 * f ≤ N := by
    have : 2 * f ≤ M * f := Nat.mul_le_mul_right f M2
    omega
  obtain ⟨tF, Ssl, Sc, Sconst⟩ := temp
  have inS : ∀ (l : Label) (i i' : ℕ), i ≤ N → i' ≤ N → i % f = i' % f → (l, i % f) ∉ Ssl →
      word (wordX F) (wordY F) l i = word (wordX F) (wordY F) l i'
        ∧ word (wordX T) (wordY T) l i = word (wordX F) (wordY F) l i := by
    intro l i i' a b e c
    obtain ⟨c0, hc⟩ := Sconst l (i % f) (Nat.mod_lt _ (by omega)) c
    have x := hc i (sF.symm ▸ a) rfl
    have y := hc i' (sF.symm ▸ b) e.symm
    exact ⟨x.1.trans y.1.symm, x.2.trans x.1.symm⟩
  have vsub : ∀ (H : Diagram), span H = N →
      (∀ (l : Label) (r : ℕ), r < f → (l, r) ∉ Ssl → ∃ c : ℤ, ∀ i ≤ N, i % f = r →
        word (wordX H) (wordY H) l i = c) → diagramVariesSet H f ⊆ Ssl := by
    intro H sH hc v hv
    obtain ⟨hr, hvar⟩ := mem_variesSet.mp hv
    by_contra hvS
    obtain ⟨c, hc'⟩ := hc v.1 v.2 hr hvS
    refine not_varies_iff.mpr (fun i k hi hk hir hkr => ?_) hvar
    rw [hc' i (by omega) hir, hc' k (by omega) hkr]
  have vF' : diagramVariesSet F f ⊆ Ssl := vsub F sF fun l r a b => by
    obtain ⟨c, hc⟩ := Sconst l r a b
    exact ⟨c, fun i hi e => (hc i (sF.symm ▸ hi) e).1⟩
  have vT' : diagramVariesSet T f ⊆ Ssl := vsub T sT fun l r a b => by
    obtain ⟨c, hc⟩ := Sconst l r a b
    exact ⟨c, fun i hi e => (hc i (sF.symm ▸ hi) e).2⟩
  have NM' : span F = M * f + w := sF.trans NM
  obtain ⟨⟨cF2, pF, cut, -⟩, -⟩ := two_positions cF f2 M2 wf NM' ((card_le_card vF').trans Sc)
  have NMT : span T = M * f + w := sT.trans NM
  obtain ⟨⟨cT2, -, -, -⟩, -⟩ := two_positions hT f2 M2 wf NMT ((card_le_card vT').trans Sc)
  have eF : diagramVariesSet F f = Ssl := eq_of_subset_of_card_le vF' (cF2.symm ▸ Sc)
  have eT : diagramVariesSet T f = Ssl := eq_of_subset_of_card_le vT' (cT2.symm ▸ Sc)
  -- positions where the two words of a comparison differ lie in the exceptional slots
  have differ : ∀ (l : Label) (i : ℕ), i ≤ N →
      word (wordX F) (wordY F) l i ≠ word (wordX T) (wordY T) l i → (l, i % f) ∈ Ssl := by
    intro l i a ne
    by_contra c
    exact ne (inS l i i a a rfl c).2.symm
  have wordne : ∀ (H H' : Diagram), span H = N → span H' = N → ∀ (i : ℕ), i ≤ N →
      (i ∈ boundaryX H ↔ i ∉ boundaryX H') → IsConnectedSkew H → IsConnectedSkew H' →
      wordX H i ≠ wordX H' i := by
    intro H H' a b i c d x y e
    rw [← wX H a i c, ← wX H' b i c, e] at d
    exact iff_not_self d
  have wordneY : ∀ (H H' : Diagram), span H = N → span H' = N → ∀ (i : ℕ), i ≤ N →
      (i ∈ boundaryY H ↔ i ∉ boundaryY H') → wordY H i ≠ wordY H' i := by
    intro H H' a b i c d e
    rw [← wY H a i c, ← wY H' b i c, e] at d
    exact iff_not_self d
  -- the two exceptional slots are the two labels at one phase, which carries both vacancies
  have slots : ∀ φ : ℕ, (Label.X, φ) ∈ Ssl → (Label.Y, φ) ∈ Ssl →
      Ssl = {(Label.X, φ), (Label.Y, φ)} := by
    intro φ a b
    symm
    refine eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.2 b)) ?_
    rw [card_pair (by simp)]
    exact Sc
  have direct : T = G := by
    rcases TG with TG | TG
    · exact TG
    exfalso
    have TX : ∀ k ≤ N, (k ∈ boundaryX T ↔ N - k ∈ boundaryY G) := by
      intro k hk
      rw [TG, mem_boundaryX_rotate cG, sG]
      exact ⟨And.right, fun c => ⟨hk, c⟩⟩
    have TY : ∀ k ≤ N, (k ∈ boundaryY T ↔ N - k ∈ boundaryX G) := by
      intro k hk
      rw [TG, mem_boundaryY_rotate cG, sG]
      exact ⟨And.right, fun c => ⟨hk, c⟩⟩
    -- the supports of the turned word
    have reflect : ∀ k : Fin (N + 1),
        (k.val ∈ boundaryX T ↔ k.val ∈ boundaryX E ∨ k = j ∨ Y k = -1)
          ∧ (k.val ∈ boundaryY T ↔ k.val ∈ boundaryY E ∨ k = j ∨ Y k = -1) := by
      intro k
      have e1 : N - k.val = k.rev.val := (rv k).symm
      have rj : k.rev.val = t.val ↔ k = j := by
        constructor
        · intro c
          have := congrArg Fin.rev (Fin.ext c : k.rev = t)
          rwa [ht, Fin.rev_rev, Fin.rev_rev] at this
        · rintro rfl
          rfl
      have rk : k.rev.val ∈ K ↔ Y k = -1 := by
        rw [mK, h.odd, neg_eq_iff_eq_neg]
      have a : k.rev.val ∈ boundaryY E ↔ k.val ∈ boundaryX E := by
        rw [← e1]
        exact (XY _ (le k)).symm
      have b : k.rev.val ∈ boundaryX E ↔ k.val ∈ boundaryY E := by
        rw [← e1, XY _ (Nat.sub_le _ _), Nat.sub_sub_self (le k)]
      refine ⟨?_, ?_⟩
      · rw [TX _ (le k), e1, GY, rj, rk, a]
      · rw [TY _ (le k), e1, GX, rj, rk, b]
    have atY : ∀ k : Fin (N + 1), Y k ≠ 0 → (Label.X, k.val % f) ∈ Ssl
        ∧ (Label.Y, k.val % f) ∈ Ssl := by
      intro k hk
      have kj : k ≠ j := fun e => hk (e ▸ Yj)
      have kv : k.val ≠ j.val := fun e => kj (Fin.ext e)
      have kn := neutral k (h.support k hk)
      have fk : (k.val ∈ boundaryX F ↔ Y k = 1) ∧ (k.val ∈ boundaryY F ↔ Y k = 1) := by
        rw [FX, FY, mK]
        exact ⟨⟨fun c => (c.resolve_left kn.2).resolve_left kv, fun c => Or.inr (Or.inr c)⟩,
          ⟨fun c => (c.resolve_left kn.1).resolve_left kv, fun c => Or.inr (Or.inr c)⟩⟩
      have tk : (k.val ∈ boundaryX T ↔ Y k = -1) ∧ (k.val ∈ boundaryY T ↔ Y k = -1) := by
        rw [(reflect k).1, (reflect k).2]
        exact ⟨⟨fun c => (c.resolve_left kn.2).resolve_left kj, fun c => Or.inr (Or.inr c)⟩,
          ⟨fun c => (c.resolve_left kn.1).resolve_left kj, fun c => Or.inr (Or.inr c)⟩⟩
      have flip : Y k = 1 ↔ ¬Y k = -1 := by
        rcases h.signed k with c | c | c
        · exact absurd c hk
        · simp [c]
        · simp [c]
      refine ⟨differ .X k.val (le k) ?_, differ .Y k.val (le k) ?_⟩
      · exact wordne F T sF sT _ (le k) (by rw [fk.1, tk.1, flip]) cF hT
      · exact wordneY F T sF sT _ (le k) (by rw [fk.2, tk.2, flip])
    obtain ⟨xq, yq⟩ := atY q (hq ▸ one_ne_zero)
    set φ := q.val % f with hφ
    have eS := slots φ xq yq
    have φf : φ < f := Nat.mod_lt _ (by omega)
    have pX := pF (Label.X, φ) (by rw [eF, eS]; simp)
    have pY := pF (Label.Y, φ) (by rw [eF, eS]; simp)
    have φw : φ ≤ w := pX.1
    have x0 : wordX F φ = 0 := by
      have := pX.2.1
      simp only [SkewRestorationClock.Words.support] at this
      omega
    have y0 : wordY F φ = 1 := by
      have := pY.2.1
      simpa only [SkewRestorationClock.Words.support] using this
    -- the vacancy `j` lies on the phase
    have jφ : j.val % f = φ := by
      by_contra ne
      have out : ∀ l : Label, (l, j.val % f) ∉ Ssl := fun l c => by
        rw [eS, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at c
        rcases c with c | c <;> exact ne c.2
      set r := j.val % f with hr
      have rf : r < f := Nat.mod_lt _ (by omega)
      obtain ⟨i, ir, iN, ij⟩ : ∃ i, i % f = r ∧ i ≤ N ∧ i ≠ j.val := by
        by_cases c : r = j.val
        · exact ⟨r + f, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt rf], by omega, by omega⟩
        · exact ⟨r, Nat.mod_eq_of_lt rf, by omega, c⟩
      have xj : wordX F j.val = 1 := (wX F sF _ (le j)).2 ((FX _).2 (Or.inr (Or.inl rfl)))
      have yj : wordY F j.val = 1 := (wY F sF _ (le j)).2 ((FY _).2 (Or.inr (Or.inl rfl)))
      have xi : wordX F i = 1 := by
        have := (inS .X j.val i (le j) iN ir.symm (out .X)).1
        exact this.symm.trans xj
      have yi : wordY F i = 1 := by
        have := (inS .Y j.val i (le j) iN ir.symm (out .Y)).1
        exact this.symm.trans yj
      have iK : i ∉ K := by
        intro c
        obtain ⟨k, -, e, rfl⟩ := mem_level.1 c
        obtain ⟨a, -⟩ := atY k (e ▸ one_ne_zero)
        exact out .X (ir ▸ a)
      have a := ((FX i).1 ((wX F sF i iN).1 xi)).resolve_right (not_or.2 ⟨ij, iK⟩)
      have b := ((FY i).1 ((wY F sF i iN).1 yi)).resolve_right (not_or.2 ⟨ij, iK⟩)
      exact pure _ a b
    have tφ : t.val % f = φ := by
      have rq : q.rev.val % f = φ := by
        have : (Label.X, q.rev.val % f) ∈ Ssl :=
          (atY q.rev (by rw [h.odd, hq]; norm_num)).1
        rw [eS, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at this
        rcases this with c | c
        exacts [c.2, absurd c.1 (by decide)]
      have e1 : j.val ≡ q.val [MOD f] := jφ.trans hφ
      have e2 : t.val + j.val = q.rev.val + q.val := by
        rw [tv, rv]
        have := le j
        have := le q
        omega
      have e3 : t.val + j.val ≡ q.rev.val + j.val [MOD f] := by
        rw [e2]
        exact Nat.ModEq.add_left _ e1.symm
      have e4 : t.val ≡ q.rev.val [MOD f] := Nat.ModEq.add_right_cancel' _ e3
      exact e4.trans rq
    -- the two words agree below the pitch, contradicting the lag
    have jf : f ≤ j.val := by
      have ne : j.val ≠ φ := fun c => by
        have := (wX F sF _ (le j)).2 ((FX _).2 (Or.inr (Or.inl rfl)))
        rw [c] at this
        omega
      by_contra c
      rw [Nat.mod_eq_of_lt (not_le.1 c)] at jφ
      exact ne jφ
    have tf : f ≤ t.val := by
      have ne : t.val ≠ φ := fun c => by
        have a : wordY F t.val = 1 := by rw [c]; exact y0
        have := (FY _).1 ((wY F sF _ (le t)).1 a)
        rcases this with d | d | d
        exacts [tn.1 d, jt d.symm, tK d]
      by_contra c
      rw [Nat.mod_eq_of_lt (not_le.1 c)] at tφ
      exact ne tφ
    have agree : ∀ k ≤ f - 1, wordX G k = wordX F k ∧ wordY G k = wordY F k := by
      intro k hk
      have kN : k ≤ N := by omega
      have kj : k ≠ j.val := by omega
      have kt : k ≠ t.val := by omega
      refine ⟨sameX G F cG cF sG sF k kN ?_, sameY G F cG cF sG sF k kN ?_⟩
      · rw [GX, FX]
        simp only [kj, kt, false_or]
      · rw [GY, FY]
        simp only [kj, kt, false_or]
    have inputs := Induction.uA_eq_of_cut cF cG (c := f - 1) (by omega) (by omega) cut agree
    have rr : uA (isConnectedSkew_rotate hT) = uA cG := by
      have s2 : span (rotate T) = N := span_rotate.trans sT
      refine uA_eq_of_boundary cG (isConnectedSkew_rotate hT) (sG.trans s2.symm) ?_ ?_
      · ext k
        rw [mem_boundaryX_rotate hT, sT]
        by_cases kN : k ≤ N
        · rw [TY _ (Nat.sub_le _ _), Nat.sub_sub_self kN]
          exact ⟨fun c => ⟨kN, c⟩, And.right⟩
        · exact ⟨fun c => absurd (sG ▸ (mem_boundaryX_iff.1 c).1) kN,
            fun c => absurd c.1 kN⟩
      · ext k
        rw [mem_boundaryY_rotate hT, sT]
        by_cases kN : k ≤ N
        · rw [TX _ (Nat.sub_le _ _), Nat.sub_sub_self kN]
          exact ⟨fun c => ⟨kN, c⟩, And.right⟩
        · exact ⟨fun c => absurd (sG ▸ (mem_boundaryY_iff.1 c).1) kN,
            fun c => absurd c.1 kN⟩
    obtain ⟨i, hi, ne⟩ := lag
    rw [rr] at ne
    exact ne (inputs i (by omega))
  -- the direct comparison
  have TX : boundaryX T = boundaryX G := by rw [direct]
  have TY : boundaryY T = boundaryY G := by rw [direct]
  have dX : (Label.X, j.val % f) ∈ Ssl := differ .X j.val (le j)
    (wordne F T sF sT _ (le j) (by
      rw [TX, FX, GX]
      simp [jK, jn.2, jt]) cF hT)
  have dY : (Label.Y, j.val % f) ∈ Ssl := differ .Y j.val (le j)
    (wordneY F T sF sT _ (le j) (by
      rw [TY, FY, GY]
      simp [jK, jn.1, jt]))
  set φ := j.val % f with hφ
  have eS := slots φ dX dY
  have φf : φ < f := Nat.mod_lt _ (by omega)
  have tφ : t.val % f = φ := by
    have : (Label.X, t.val % f) ∈ Ssl := differ .X t.val (le t)
      (wordne F T sF sT _ (le t) (by
        rw [TX, FX, GX]
        simp [tK, tn.2, jt.symm]) cF hT)
    rw [eS, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at this
    rcases this with c | c
    exacts [c.2, absurd c.1 (by decide)]
  have pX := pF (Label.X, φ) (by rw [eF, eS]; simp)
  have φw : φ ≤ w := pX.1
  -- the width is twice the phase
  have N2 : N % f = (2 * φ) % f := by
    have e : N = j.val + t.val := by
      rw [tv]
      have := le j
      omega
    rw [e, Nat.add_mod, ← hφ, tφ, two_mul]
  have w2 : w = 2 * φ := by
    rw [hw, N2]
    rcases lt_or_ge (2 * φ) f with c | c
    · exact Nat.mod_eq_of_lt c
    · rw [hw, N2, Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)] at φw
      omega
  -- stationarity off the phase
  have other : ∀ i ≤ N, i % f ≠ φ → ∀ l : Label, (l, i % f) ∉ Ssl := by
    intro i _ ne l c
    rw [eS, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at c
    rcases c with c | c <;> exact ne c.2
  have mirror : ∀ i ≤ N, i % f ≠ φ → (N - i) % f ≠ φ := by
    intro i iN ne c
    have e : (N - i) + i = j.val + t.val := by
      rw [tv]
      have := le j
      omega
    have a : (N - i) + i ≡ φ + φ [MOD f] := by
      rw [e]
      exact Nat.ModEq.add (show j.val ≡ φ [MOD f] by
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt φf])
        (show t.val ≡ φ [MOD f] by
          unfold Nat.ModEq
          rw [tφ, Nat.mod_eq_of_lt φf])
    have b : N - i ≡ φ [MOD f] := by
      unfold Nat.ModEq
      rw [c, Nat.mod_eq_of_lt φf]
    have d := Nat.ModEq.add_left_cancel b a
    exact ne (d.trans (Nat.mod_eq_of_lt φf))
  have FXi : ∀ i i', i ≤ N → i' ≤ N → i % f = i' % f → i % f ≠ φ →
      (i ∈ boundaryX F ↔ i' ∈ boundaryX F) ∧ (i ∈ boundaryY F ↔ i' ∈ boundaryY F) := by
    intro i i' a b e ne
    have x := (inS .X i i' a b e (other i a ne .X)).1
    have y := (inS .Y i i' a b e (other i a ne .Y)).1
    change wordX F i = wordX F i' at x
    change wordY F i = wordY F i' at y
    rw [← wX F sF i a, ← wX F sF i' b, ← wY F sF i a, ← wY F sF i' b, x, y]
    exact ⟨Iff.rfl, Iff.rfl⟩
  -- the signed list read off the word and its reflection
  have read : ∀ k : Fin (N + 1), k.val % f ≠ φ →
      (Y k = 1 ↔ k.val ∈ boundaryX F ∧ k.rev.val ∉ boundaryY F)
        ∧ (Y k = -1 ↔ k.val ∉ boundaryX F ∧ k.rev.val ∈ boundaryY F) := by
    intro k ne
    have kj : k.val ≠ j.val := fun c => ne (c ▸ hφ.symm)
    have rkj : k.rev.val ≠ j.val := fun c => by
      have m := mirror k.val (le k) ne
      rw [← rv, c, ← hφ] at m
      exact m rfl
    have a : k.val ∈ boundaryX F ↔ k.val ∈ boundaryX E ∨ Y k = 1 := by
      rw [FX, mK]
      simp only [kj, false_or]
    have b : k.rev.val ∈ boundaryY F ↔ k.val ∈ boundaryX E ∨ Y k = -1 := by
      rw [FY, mK, h.odd, neg_eq_iff_eq_neg]
      simp only [rkj, false_or]
      rw [rv, ← XY _ (le k)]
    have excl : k.val ∈ boundaryX E → Y k = 0 := fun c => by
      by_contra d
      exact (neutral k (h.support k d)).2 c
    rw [a, b]
    rcases h.signed k with c | c | c
    · simp [c]
    · have : k.val ∉ boundaryX E := fun d => by
        rw [excl d] at c
        exact zero_ne_one c
      simp [c, this]
    · have : k.val ∉ boundaryX E := fun d => by
        rw [excl d] at c
        exact absurd c (by norm_num)
      simp [c, this]
  have Yst : ∀ i i' : Fin (N + 1), i.val % f = i'.val % f → i.val % f ≠ φ → Y i = Y i' := by
    intro i i' e ne
    have ne' : i'.val % f ≠ φ := e ▸ ne
    have rm : i.rev.val % f = i'.rev.val % f := by
      have s1 : i.rev.val + i.val = i'.rev.val + i'.val := by
        rw [rv, rv]
        have := le i
        have := le i'
        omega
      have s2 : i.rev.val + i.val ≡ i'.rev.val + i.val [MOD f] := by
        rw [s1]
        exact Nat.ModEq.add_left _ (Nat.ModEq.symm e)
      exact Nat.ModEq.add_right_cancel' _ s2
    have rn : i.rev.val % f ≠ φ := by
      rw [rv]
      exact mirror _ (le i) ne
    have x := (FXi _ _ (le i) (le i') e ne).1
    have y := (FXi _ _ (le i.rev) (le i'.rev) rm rn).2
    have p : Y i = 1 ↔ Y i' = 1 := by rw [(read i ne).1, (read i' ne').1, x, y]
    have m : Y i = -1 ↔ Y i' = -1 := by rw [(read i ne).2, (read i' ne').2, x, y]
    rcases h.signed i with c | c | c <;> rcases h.signed i' with c' | c' | c' <;>
      rw [c, c'] at p m ⊢ <;> revert p m <;> norm_num
  have Est : ∀ i i', i ≤ N → i' ≤ N → i % f = i' % f → i % f ≠ φ →
      (i ∈ boundaryX E ↔ i' ∈ boundaryX E) ∧ (i ∈ boundaryY E ↔ i' ∈ boundaryY E) := by
    intro i i' a b e ne
    have ne' : i' % f ≠ φ := e ▸ ne
    have ij : i ≠ j.val := fun c => ne (c ▸ hφ.symm)
    have i'j : i' ≠ j.val := fun c => ne' (c ▸ hφ.symm)
    have y := Yst ⟨i, by omega⟩ ⟨i', by omega⟩ e ne
    have kk : i ∈ K ↔ i' ∈ K := by
      have p := mK ⟨i, by omega⟩
      have p' := mK ⟨i', by omega⟩
      change i ∈ K ↔ _ at p
      change i' ∈ K ↔ _ at p'
      rw [p, p', y]
    have out : ∀ z : ℕ, ∀ hz : z ≤ N, z ∈ K →
        z ∉ boundaryX E ∧ z ∉ boundaryY E := by
      intro z _ c
      obtain ⟨k, -, ev, rfl⟩ := mem_level.1 c
      have := neutral k (h.support k (ev ▸ one_ne_zero))
      exact ⟨this.2, this.1⟩
    have x := FXi i i' a b e ne
    by_cases c : i ∈ K
    · have d := kk.1 c
      exact ⟨iff_of_false (out i a c).1 (out i' b d).1,
        iff_of_false (out i a c).2 (out i' b d).2⟩
    · have d : i' ∉ K := fun d => c (kk.2 d)
      have u := x.1
      have v := x.2
      rw [FX, FX] at u
      rw [FY, FY] at v
      simp only [ij, i'j, c, d, or_false] at u v
      exact ⟨u, v⟩
  by_cases zero : ∀ i : Fin (N + 1), i.val % f = φ → Y i = 0
  · exact ⟨f, φ, f2, fN, φf, rfl, tφ, Est, Yst, zero⟩
  -- descend to the outers
  push Not at zero
  obtain ⟨i0, i0φ, i0Y⟩ := zero
  have vT2 : diagramVariesSet G f = {(Label.X, φ), (Label.Y, φ)} := by rw [← direct, eT, eS]
  have vF2 : diagramVariesSet F f = {(Label.X, φ), (Label.Y, φ)} := by rw [eF, eS]
  obtain ⟨DF, DG, cDF, cDG, sDF, sDG, co, wDF, wDG⟩ := exists_sampled cF cG sF sG hs pχ pχ' ω chF
    (direct ▸ chT) per f2 M2 wf NM hw vF2 vT2
  have NMf : N = M * f + 2 * φ := by rw [← w2]; exact NM
  -- the sampled positions
  have pos : ∀ m ≤ M, m * f + φ ≤ N := fun m mM => by
    have := Nat.mul_le_mul_right f mM
    omega
  set sm : Fin (M + 1) → Fin (N + 1) := fun m =>
    ⟨m.val * f + φ, Nat.lt_succ_of_le (pos _ (Nat.lt_succ_iff.1 m.isLt))⟩ with hsm
  have smrev : ∀ m : Fin (M + 1), sm m.rev = (sm m).rev := by
    intro m
    refine Fin.ext ?_
    have mM : m.val ≤ M := Nat.lt_succ_iff.1 m.isLt
    have rm : m.rev.val = M - m.val := by rw [Fin.val_rev]; omega
    have mul : (M - m.val) * f + m.val * f = M * f := by
      rw [← add_mul, Nat.sub_add_cancel mM]
    rw [rv]
    simp only [hsm, rm]
    omega
  have sminj : Function.Injective sm := fun a b e => by
    have := Fin.mk.inj e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < f) (by omega))
  set Y' : Fin (M + 1) → ℤ := Y ∘ sm with hY'
  -- the pure word of the outers
  set X0 : ℕ → ℤ := fun m => if m * f + φ ∈ boundaryX E then 1 else 0 with hX0
  set Y0 : ℕ → ℤ := fun m => if m * f + φ ∈ boundaryY E then 1 else 0 with hY0
  set C : ℕ → ℤ := fun m => if m * f + φ = j.val ∨ m * f + φ ∈ K then 1 else 0 with hC
  have dec : ∀ m ≤ M, wordX DF m = X0 m + C m ∧ wordY DF m = Y0 m + C m := by
    intro m mM
    have pm := pos m mM
    have cx : m * f + φ = j.val ∨ m * f + φ ∈ K →
        m * f + φ ∉ boundaryX E ∧ m * f + φ ∉ boundaryY E := by
      rintro (c | c)
      · rw [c]
        exact ⟨jn.2, jn.1⟩
      · obtain ⟨k, -, ev, e⟩ := mem_level.1 c
        rw [← e]
        have := neutral k (h.support k (ev ▸ one_ne_zero))
        exact ⟨this.2, this.1⟩
    have split : ∀ (w0 : ℤ) (A B : Prop) [Decidable A] [Decidable B], (w0 = 0 ∨ w0 = 1) →
        (w0 = 1 ↔ A ∨ B) → (B → ¬A) → w0 = (if A then 1 else 0) + if B then 1 else 0 := by
      intro w0 A B _ _ b01 iff ex
      by_cases a : A <;> by_cases b : B
      · exact absurd a (ex b)
      · rw [ite_eq_left a, ite_eq_right b, iff.2 (Or.inl a), add_zero]
      · rw [ite_eq_right a, ite_eq_left b, iff.2 (Or.inr b), zero_add]
      · rw [ite_eq_right a, ite_eq_right b, add_zero]
        exact b01.resolve_right fun c => (iff.1 c).elim a b
    rw [(wDF m mM).1, (wDF m mM).2]
    refine ⟨split _ _ _ (bit F cF sF _ pm).1 ?_ fun c => (cx c).1,
      split _ _ _ (bit F cF sF _ pm).2 ?_ fun c => (cx c).2⟩
    · rw [wX F sF _ pm, FX]
    · rw [wY F sF _ pm, FY]
  have cwD := closedWord_wordX_wordY cDF
  have C0 : C 0 = 0 := by
    rcases (show C 0 = 0 ∨ C 0 = 1 by simp only [hC]; split_ifs <;> simp) with c | c
    · exact c
    exfalso
    have a := (dec 0 (Nat.zero_le _)).1
    rw [wordX_zero, c] at a
    have : 0 ≤ X0 0 := by simp only [hX0]; split_ifs <;> simp
    omega
  have CM : C M = 0 := by
    rcases (show C M = 0 ∨ C M = 1 by simp only [hC]; split_ifs <;> simp) with c | c
    · exact c
    exfalso
    have a := (dec M le_rfl).2
    rw [← sDF, wordY_span cDF, sDF, c] at a
    have : 0 ≤ Y0 M := by simp only [hY0]; split_ifs <;> simp
    omega
  have closed : ClosedWord M X0 Y0 := by
    have height : ∀ k ≤ M, wordHeight X0 Y0 k = wordHeight (wordX DF) (wordY DF) k := by
      intro k hk
      unfold wordHeight
      refine sum_congr rfl fun m hm => ?_
      have mk : m ≤ M := (Nat.lt_succ_iff.1 (mem_range.1 hm)).trans hk
      rw [(dec m mk).1, (dec m mk).2]
      ring
    have d0 := dec 0 (Nat.zero_le _)
    have dM := dec M le_rfl
    rw [C0, add_zero, add_zero, wordX_zero, wordY_zero] at d0
    have sx := wordX_span cDF
    have sy := wordY_span cDF
    rw [sDF] at sx sy
    rw [CM, add_zero, add_zero, sx, sy] at dM
    refine ⟨by omega, ⟨d0.2.symm, d0.1.symm⟩, ⟨dM.2.symm, dM.1.symm⟩,
      fun m _ _ => ⟨?_, ?_⟩, fun k hk => ?_, ?_⟩
    · simp only [hX0]
      split_ifs <;> simp
    · simp only [hY0]
      split_ifs <;> simp
    · rw [height k hk.le]
      exact cwD.height_pos k (sDF.symm ▸ hk)
    · rw [height M le_rfl, ← sDF]
      exact cwD.height_span
  obtain ⟨E', hE', sE', wE', -⟩ := exists_connectedSkew_of_closedWord closed
  have EX : ∀ m, m ∈ boundaryX E' ↔ m ≤ M ∧ m * f + φ ∈ boundaryX E := by
    intro m
    rw [mem_boundaryX_iff, sE']
    refine and_congr_right fun mM => ?_
    rw [(wE' m mM).1]
    simp only [hX0]
    split_ifs with c <;> simp [c]
  have EY : ∀ m, m ∈ boundaryY E' ↔ m ≤ M ∧ m * f + φ ∈ boundaryY E := by
    intro m
    rw [mem_boundaryY_iff, sE']
    refine and_congr_right fun mM => ?_
    rw [(wE' m mM).2]
    simp only [hY0]
    split_ifs with c <;> simp [c]
  set S' : Finset (Fin (M + 1)) := univ.filter fun m =>
    m.val ∉ boundaryY E' ∧ m.val ∉ boundaryX E' with hS'
  have mS' : ∀ m, m ∈ S' ↔ m.val ∉ boundaryY E' ∧ m.val ∉ boundaryX E' := fun m => by
    rw [hS', mem_filter]
    simp
  have mle : ∀ m : Fin (M + 1), m.val ≤ M := fun m => Nat.lt_succ_iff.1 m.isLt
  have neut' : ∀ m : Fin (M + 1), m ∈ S' ↔ (sm m).val ∉ boundaryY E
      ∧ (sm m).val ∉ boundaryX E := by
    intro m
    rw [mS', EY, EX]
    simp only [mle m, true_and]
    rfl
  -- the vacancies of the outer
  set m0 := j.val / f with hm0
  have jm : m0 * f + φ = j.val := by
    rw [hm0, hφ, Nat.div_add_mod']
  have m0M : m0 ≤ M := by
    by_contra c
    have := Nat.mul_le_mul_right f (show M + 1 ≤ m0 by omega)
    rw [add_mul, one_mul] at this
    have := le j
    omega
  set j' : Fin (M + 1) := ⟨m0, Nat.lt_succ_of_le m0M⟩ with hj'
  have sj : sm j' = j := Fin.ext jm
  have sj' : sm j'.rev = t := by rw [smrev, sj]
  have setting : ComplementarySetting E' M S' Y' j' :=
    { conn := hE'
      span_eq := sE'
      pos := by omega
      pure := disjoint_left.2 fun m a b =>
        pure _ ((EX m).1 b).2 ((EY m).1 a).2
      symm := fun m mM => by
        rw [EX, EY]
        have e := congrArg Fin.val (smrev ⟨m, Nat.lt_succ_of_le mM⟩)
        rw [rv] at e
        have rm : (Fin.rev (⟨m, Nat.lt_succ_of_le mM⟩ : Fin (M + 1))).val = M - m := by
          rw [Fin.val_rev]
          change M + 1 - (m + 1) = M - m
          omega
        simp only [hsm, rm] at e
        simp only [mM, Nat.sub_le, true_and]
        rw [e]
        exact XY _ (pos m mM)
      neutral := fun m => mS' m
      signed := fun m => h.signed _
      support := fun m c => by
        rw [neut']
        exact neutral _ (h.support _ c)
      nonempty := by
        have i0j : i0.val / f ≤ M := by
          by_contra c
          have := Nat.mul_le_mul_right f (show M + 1 ≤ i0.val / f by omega)
          rw [add_mul, one_mul] at this
          have := Nat.div_add_mod' i0.val f
          have := le i0
          omega
        refine ⟨⟨i0.val / f, Nat.lt_succ_of_le i0j⟩, ?_⟩
        have e : sm ⟨i0.val / f, Nat.lt_succ_of_le i0j⟩ = i0 := by
          refine Fin.ext ?_
          change i0.val / f * f + φ = i0.val
          rw [← i0φ, Nat.div_add_mod']
        rw [hY', Function.comp_apply, e]
        exact i0Y
      odd := fun m => by
        rw [hY', Function.comp_apply, Function.comp_apply, smrev, h.odd]
      mem := by
        rw [neut', sj]
        exact jn
      outside := by
        rw [hY', Function.comp_apply, sj]
        exact Yj
      distinct := fun c => by
        have := congrArg sm c
        rw [sj, sj'] at this
        exact h.distinct this }
  have MN : M < N := Nat.div_lt_self (by omega) (by omega)
  -- the outers are the installations on the outer pure word
  set K' := level S' Y' 1 with hK'
  have mK' : ∀ m, m ∈ K' ↔ m ≤ M ∧ m * f + φ ∈ K := by
    intro m
    rw [hK', mem_level]
    constructor
    · rintro ⟨a, -, e, rfl⟩
      exact ⟨mle a, (mK (sm a)).2 e⟩
    · rintro ⟨mM, c⟩
      refine ⟨⟨m, Nat.lt_succ_of_le mM⟩, setting.support _ ?_, ?_, rfl⟩
      · rw [show Y' ⟨m, Nat.lt_succ_of_le mM⟩ = 1 from (mK (sm ⟨m, Nat.lt_succ_of_le mM⟩)).1 c]
        exact one_ne_zero
      · exact (mK (sm ⟨m, Nat.lt_succ_of_le mM⟩)).1 c
  have outer : ∀ (H D : Diagram), span H = N → IsConnectedSkew H → IsConnectedSkew D →
      span D = M → (∀ m ≤ M, wordX D m = wordX H (m * f + φ)
        ∧ wordY D m = wordY H (m * f + φ)) → ∀ v : Fin (M + 1), v ∈ S' →
      (∀ k, k ∈ boundaryX H ↔ k ∈ boundaryX E ∨ k = (sm v).val ∨ k ∈ K) →
      (∀ k, k ∈ boundaryY H ↔ k ∈ boundaryY E ∨ k = (sm v).val ∨ k ∈ K) →
      cellSchur D = cellSchur (installed E' (insert v.val K')) := by
    intro H D sH cH cD sD wd v vS hX hY
    have nv : Neutral E' (insert v.val K') := by
      intro m hm
      rcases mem_insert.1 hm with rfl | hm
      · exact ⟨sE'.symm ▸ mle v, (mS' v).1 vS⟩
      · obtain ⟨a, aS, -, rfl⟩ := mem_level.1 hm
        exact ⟨sE'.symm ▸ mle a, (mS' a).1 aS⟩
    have cI := isConnectedSkew_installed hE' nv
    have sI : span (installed E' (insert v.val K')) = M := (span_installed hE' nv).trans sE'
    have same : ∀ m, (m ≤ M ∧ (m * f + φ = (sm v).val ∨ m * f + φ ∈ K)) ↔ (m = v.val ∨ m ∈ K') := by
      intro m
      constructor
      · rintro ⟨mM, c | c⟩
        · have : sm ⟨m, Nat.lt_succ_of_le mM⟩ = sm v := Fin.ext c
          exact Or.inl (congrArg Fin.val (sminj this))
        · exact Or.inr ((mK' m).2 ⟨mM, c⟩)
      · rintro (rfl | c)
        · exact ⟨mle v, Or.inl rfl⟩
        · exact ⟨((mK' m).1 c).1, Or.inr ((mK' m).1 c).2⟩
    have bx : boundaryX (installed E' (insert v.val K')) = boundaryX D := by
      ext m
      rw [mem_boundaryX_installed hE' nv, mem_insert, EX, ← same, mem_boundaryX_iff (A := D), sD]
      constructor
      · intro c
        have mM : m ≤ M := c.elim (fun c => c.1) fun c => c.1
        refine ⟨mM, ?_⟩
        rw [(wd m mM).1, wX H sH _ (pos m mM), hX]
        exact c.imp (fun c => c.2) fun c => c.2
      · rintro ⟨mM, c⟩
        rw [(wd m mM).1, wX H sH _ (pos m mM), hX] at c
        exact c.imp (fun c => ⟨mM, c⟩) fun c => ⟨mM, c⟩
    have by' : boundaryY (installed E' (insert v.val K')) = boundaryY D := by
      ext m
      rw [mem_boundaryY_installed hE' nv, mem_insert, EY, ← same, mem_boundaryY_iff (A := D), sD]
      constructor
      · intro c
        have mM : m ≤ M := c.elim (fun c => c.1) fun c => c.1
        refine ⟨mM, ?_⟩
        rw [(wd m mM).2, wY H sH _ (pos m mM), hY]
        exact c.imp (fun c => c.2) fun c => c.2
      · rintro ⟨mM, c⟩
        rw [(wd m mM).2, wY H sH _ (pos m mM), hY] at c
        exact c.imp (fun c => ⟨mM, c⟩) fun c => ⟨mM, c⟩
    obtain ⟨u, e⟩ := Induction.eq_translate_of_boundary cI cD (sI.trans sD.symm) bx by'
    rw [e, cellSchur_translate]
  have coq : cellSchur (installed E' (insert j'.val K'))
      = cellSchur (installed E' (insert j'.rev.val K')) := by
    rw [← outer F DF sF cF cDF sDF wDF j' setting.mem (by rw [sj]; exact FX)
      (by rw [sj]; exact FY), ← outer G DG sG cG cDG sDG wDG j'.rev (by
        rw [neut', sj']
        exact tn) (by rw [sj']; exact GX) (by rw [sj']; exact GY)]
    exact co
  obtain ⟨g, ψ, g2, gM, ψg, jψ, tψ, E'st, Y'st, Y'0⟩ :=
    IH M MN E' S' Y' j' setting (fun n hn => hF n (hn.trans MN)) coq
  -- lift the double of the outer
  have G2 : 2 ≤ f * g := le_trans g2 (Nat.le_mul_of_pos_left g (by omega))
  have GN : f * g ≤ N / 2 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : g * 2 ≤ M := (Nat.le_div_iff_mul_le (by omega)).1 gM
    have h2 := Nat.mul_le_mul_left f h1
    rw [show f * g * 2 = f * (g * 2) by ring]
    have : f * M = M * f := Nat.mul_comm _ _
    omega
  set Φ := f * ψ + φ with hΦ
  have ΦG : Φ < f * g := by
    have := Nat.mul_le_mul_left f (show ψ + 1 ≤ g by omega)
    rw [mul_add, mul_one] at this
    omega
  have residue : ∀ i, i % (f * g) % f = i % f := fun i =>
    Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)
  have decomp : ∀ i, i % f = φ → (i % (f * g) = Φ ↔ (i / f) % g = ψ) := by
    intro i e
    have h1 : i % (f * g) = i % f + f * (i / f % g) := Nat.mod_mul
    rw [h1, e, hΦ, add_comm φ]
    constructor
    · intro c
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < f) (Nat.add_right_cancel c)
    · intro c
      rw [c]
  have onphase : ∀ v : Fin (N + 1), ∀ m : Fin (M + 1), sm m = v → m.val % g = ψ →
      v.val % (f * g) = Φ := by
    intro v m e c
    have ev : v.val = m.val * f + φ := by rw [← e]
    have vf : v.val % f = φ := by
      rw [ev, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt φf]
    have vd : v.val / f = m.val := by
      rw [ev, add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < f), Nat.div_eq_of_lt φf, zero_add]
    exact (decomp _ vf).2 (vd ▸ c)
  -- positions on the sampled phase
  have sample : ∀ i ≤ N, i % f = φ → ∃ m : Fin (M + 1), (sm m).val = i ∧ m.val = i / f := by
    intro i iN e
    have e1 := Nat.div_add_mod' i f
    rw [e] at e1
    have iM : i / f ≤ M := by
      by_contra c
      have := Nat.mul_le_mul_right f (show M + 1 ≤ i / f by omega)
      rw [add_mul, one_mul] at this
      omega
    exact ⟨⟨i / f, Nat.lt_succ_of_le iM⟩, e1, rfl⟩
  have split : ∀ i i' : ℕ, i % (f * g) = i' % (f * g) → i % f = i' % f
      ∧ (i % f = φ → (i / f) % g = (i' / f) % g) := by
    intro i i' e
    have a : i % f = i' % f := by rw [← residue i, ← residue i', e]
    refine ⟨a, fun c => ?_⟩
    have h1 : i % (f * g) = i % f + f * (i / f % g) := Nat.mod_mul
    have h2 : i' % (f * g) = i' % f + f * (i' / f % g) := Nat.mod_mul
    rw [h1, h2, a] at e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < f) (Nat.add_left_cancel e)
  have offψ : ∀ i, i % f = φ → i % (f * g) ≠ Φ → (i / f) % g ≠ ψ := fun i e ne c =>
    ne ((decomp i e).2 c)
  refine ⟨f * g, Φ, G2, GN, ΦG, ?_, ?_, ?_, ?_, ?_⟩
  · exact onphase j j' sj jψ
  · exact onphase t j'.rev sj' tψ
  · intro i i' a b e ne
    obtain ⟨e1, e2⟩ := split i i' e
    by_cases c : i % f = φ
    · obtain ⟨m, mi, mv⟩ := sample i a c
      obtain ⟨m', mi', mv'⟩ := sample i' b (e1 ▸ c)
      have := E'st m.val m'.val (mle m) (mle m') (by rw [mv, mv']; exact e2 c)
        (by rw [mv]; exact offψ i c ne)
      rw [EX, EX, EY, EY] at this
      simp only [mle, true_and] at this
      have v1 : m.val * f + φ = i := mi
      have v2 : m'.val * f + φ = i' := mi'
      rwa [v1, v2] at this
    · exact Est i i' a b e1 c
  · intro i i' e ne
    obtain ⟨e1, e2⟩ := split _ _ e
    by_cases c : i.val % f = φ
    · obtain ⟨m, mi, mv⟩ := sample _ (le i) c
      obtain ⟨m', mi', mv'⟩ := sample _ (le i') (e1 ▸ c)
      have := Y'st m m' (by rw [mv, mv']; exact e2 c) (by rw [mv]; exact offψ _ c ne)
      rwa [hY', Function.comp_apply, Function.comp_apply, Fin.ext mi, Fin.ext mi'] at this
    · exact Yst i i' e1 c
  · intro i e
    have c : i.val % f = φ := by
      rw [← residue, e, hΦ, Nat.mul_add_mod, Nat.mod_eq_of_lt φf]
    obtain ⟨m, mi, mv⟩ := sample _ (le i) c
    have := Y'0 m (by rw [mv]; exact (decomp _ c).1 e)
    rwa [hY', Function.comp_apply, Fin.ext mi] at this

/-- **The second assertion of `lem:complementary-sites`.**  Under `E_{<N}`, the test gives a
symmetric pure double containing the pair, with `Y` stationary outside and zero on the double. -/
theorem complementary_double (h : ComplementarySetting E N S Y j) (hE : OrientedBelow N)
    (y : PowerSeries HField) (hy : IsMotion h.conn N (signAt S Y) y)
    (test : PowerSeries.coeff j.val (signal h.conn N)
          * PowerSeries.coeff j.rev.val (signal h.conn N * y)
        = PowerSeries.coeff j.rev.val (signal h.conn N)
          * PowerSeries.coeff j.val (signal h.conn N * y)) :
    SymmetricDouble E N Y j :=
  symmetricDouble_of_coequal N E S Y j h (fun n hn => (hE n hn).firstMarkAt)
    ((complementaryTest E N S Y j h y hy).1 test)

/-- The conclusion on the row of nine cells: pitch `3`, phase `0`. -/
theorem symmetricDouble_coequalInstance :
    SymmetricDouble CoequalInstance.E 9 CoequalInstance.Y 3 := by
  refine ⟨3, 0, by omega, by omega, by omega, by decide, by decide, ?_,
    by unfold CoequalInstance.Y; decide, by unfold CoequalInstance.Y; decide⟩
  intro i i' _ _ e ne
  rw [CoequalInstance.XE, CoequalInstance.YE]
  simp only [mem_singleton]
  omega

end SkewExistenceAyb
