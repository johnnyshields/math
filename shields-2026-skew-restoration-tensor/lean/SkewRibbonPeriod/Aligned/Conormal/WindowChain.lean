-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/WindowChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/WindowChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/WindowChain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.CapBridge

/-!
# Propagation of the window coframes along the ordered conormal chain

Formalizes the cancellation paragraphs of `lem:conormal-caps` in
`shields-2026-skew-ribbon-period.tex` (`app:aligned`): the left endpoint, consecutive and right
endpoint numerator identities
`g_{F,+} g_{V_1,-} ≡ g_{V_i,+} g_{V_{i+1},-} ≡ g_{V_e,+} g_{F,-} ≡ g_{U,+} g_{U,-} (mod z^q)`,
together with the native two-cap products `g_{V_i,+} g_{V_i,-} ≡ g_{U,+} g_{U,-}`, force
`g_{F,+} = g_{V_1,+}`, `g_{F,-} = g_{V_1,-}`, and `g_{V_i,±} = g_{V_1,±}` for every occurrence
(`window_chain`).  Every coframe has constant term one and degree below `q`, so each cancellation
is `trunc_cancel`.  With `srcR_injective`, equal coframes of weak caps give equal flags
(`window_chain_flags`).

The hypotheses of `window_chain` are the normalized link identities on the last open band; their
derivation from the conormal chain modulo a high prime is not formalized here.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Polynomial

/-- Congruence modulo `z^q`. -/
def TruncEq {K : Type*} [Field K] (q : ℕ) (a b : K[X]) : Prop := ∀ t < q, a.coeff t = b.coeff t

theorem TruncEq.symm {K : Type*} [Field K] {q : ℕ} {a b : K[X]} (h : TruncEq q a b) :
    TruncEq q b a := fun t ht => (h t ht).symm

theorem TruncEq.trans {K : Type*} [Field K] {q : ℕ} {a b c : K[X]} (h : TruncEq q a b)
    (h' : TruncEq q b c) : TruncEq q a c := fun t ht => (h t ht).trans (h' t ht)

/-- Cancellation of a factor on the left. -/
theorem trunc_cancel_left {K : Type*} [Field K] {q : ℕ} (hq : 0 < q) {a a' b : K[X]}
    (hb : b.coeff 0 = 1) (ha : a.natDegree < q) (ha' : a'.natDegree < q)
    (h : TruncEq q (b * a) (b * a')) : a = a' :=
  trunc_cancel hq hb ha ha' fun t ht => by rw [mul_comm a, mul_comm a']; exact h t ht

/-- **The window chain.**  Let `Fp, Fm` be the source caps, `Vp i, Vm i` (`i < e`, `e ≥ 1`) the
window coframes of the occurrences, and `T` the native two-cap product.  If every coframe has
constant term one and degree below `q`, the native products are `T` modulo `z^q`, and so are the
left endpoint, consecutive and right endpoint products, then the source caps are the windows of
the first occurrence, and every occurrence carries the same pair of windows. -/
theorem window_chain {K : Type*} [Field K] {q e : ℕ} (hq : 0 < q) (he : 0 < e)
    {Fp Fm T : K[X]} {Vp Vm : ℕ → K[X]}
    (hFp0 : Fp.coeff 0 = 1) (hFm0 : Fm.coeff 0 = 1)
    (hVp0 : ∀ i < e, (Vp i).coeff 0 = 1) (hVm0 : ∀ i < e, (Vm i).coeff 0 = 1)
    (hFpd : Fp.natDegree < q) (hFmd : Fm.natDegree < q)
    (hVpd : ∀ i < e, (Vp i).natDegree < q) (hVmd : ∀ i < e, (Vm i).natDegree < q)
    (hnat : ∀ i < e, TruncEq q (Vp i * Vm i) T)
    (hleft : TruncEq q (Fp * Vm 0) T)
    (hlink : ∀ i, i + 1 < e → TruncEq q (Vp i * Vm (i + 1)) T)
    (hright : TruncEq q (Vp (e - 1) * Fm) T) :
    Fp = Vp 0 ∧ Fm = Vm 0 ∧ ∀ i < e, Vp i = Vp 0 ∧ Vm i = Vm 0 := by
  have hFp : Fp = Vp 0 :=
    trunc_cancel hq (hVm0 0 he) hFpd (hVpd 0 he) (hleft.trans (hnat 0 he).symm)
  have hV : ∀ i < e, Vp i = Vp 0 ∧ Vm i = Vm 0 := by
    intro i hi
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      obtain ⟨hp, hm⟩ := ih (by omega)
      have hm' : Vm (i + 1) = Vm i :=
        trunc_cancel_left hq (hVp0 i (by omega)) (hVmd _ hi) (hVmd i (by omega))
          ((hlink i hi).trans (hnat i (by omega)).symm)
      have hp' : Vp (i + 1) = Vp i := by
        refine trunc_cancel hq (hVm0 (i + 1) hi) (hVpd _ hi) (hVpd i (by omega)) ?_
        have h1 := hnat (i + 1) hi
        have h2 := hnat i (by omega)
        rw [hm'] at h1
        rw [hm']
        exact h1.trans h2.symm
      exact ⟨hp'.trans hp, hm'.trans hm⟩
  refine ⟨hFp, ?_, hV⟩
  have hFm : Fm = Vm (e - 1) :=
    trunc_cancel_left hq (hVp0 (e - 1) (by omega)) hFmd (hVmd _ (by omega))
      (hright.trans (hnat (e - 1) (by omega)).symm)
  rw [hFm, (hV (e - 1) (by omega)).2]

open SkewCoframeRigidity.CapRecognition Response in
/-- **The window chain on flags.**  When the source caps and the first occurrence's windows are the
lower coframes of weak caps, `window_chain` identifies the two caps' complete flags. -/
theorem window_chain_flags {q e r r' s s' : ℕ} (hq : 0 < q) (he : 0 < e)
    (cFp : WeakCap r) (cFm : WeakCap s) (cVp : WeakCap r') (cVm : WeakCap s')
    {T : LamK[X]} {Vp Vm : ℕ → LamK[X]} (hVp : Vp 0 = srcR cVp.X cVp.Y)
    (hVm : Vm 0 = srcR cVm.X cVm.Y)
    (hFp0 : (srcR cFp.X cFp.Y).coeff 0 = 1) (hFm0 : (srcR cFm.X cFm.Y).coeff 0 = 1)
    (hVp0 : ∀ i < e, (Vp i).coeff 0 = 1) (hVm0 : ∀ i < e, (Vm i).coeff 0 = 1)
    (hFpd : (srcR cFp.X cFp.Y).natDegree < q) (hFmd : (srcR cFm.X cFm.Y).natDegree < q)
    (hVpd : ∀ i < e, (Vp i).natDegree < q) (hVmd : ∀ i < e, (Vm i).natDegree < q)
    (hnat : ∀ i < e, TruncEq q (Vp i * Vm i) T)
    (hleft : TruncEq q (srcR cFp.X cFp.Y * Vm 0) T)
    (hlink : ∀ i, i + 1 < e → TruncEq q (Vp i * Vm (i + 1)) T)
    (hright : TruncEq q (Vp (e - 1) * srcR cFm.X cFm.Y) T) :
    (∃ h : r = r', ∀ i : Fin r,
        cVp.X (Fin.cast h i) = cFp.X i ∧ cVp.Y (Fin.cast h i) = cFp.Y i) ∧
      ∃ h : s = s', ∀ i : Fin s,
        cVm.X (Fin.cast h i) = cFm.X i ∧ cVm.Y (Fin.cast h i) = cFm.Y i := by
  obtain ⟨h1, h2, -⟩ := window_chain hq he hFp0 hFm0 hVp0 hVm0 hFpd hFmd hVpd hVmd hnat hleft
    hlink hright
  exact ⟨srcR_injective cFp cVp (h1.trans hVp), srcR_injective cFm cVm (h2.trans hVm)⟩

end SkewRibbonPeriod
