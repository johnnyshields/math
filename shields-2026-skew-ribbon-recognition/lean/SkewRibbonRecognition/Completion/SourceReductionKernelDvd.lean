/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionNativeChannelsE

/-!
# Divisibility of the leading form of the kernel derivative

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("The normalized mask
budget"): the leading form of `∂_{t_*}` of a cleared restoration kernel entry is divisible by
`C^{2M}`, because each term is a product of a cleared port row and a cleared port column, each
divisible by `C^M` (`kernel_dh_dvd`).  The actual source instance is `e_kernel_dh_dvd`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section kernelDvd

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {r v : ℤ} {tg : ℕ+} {lam c0 : ℤ} {N : Matrix ι ι Lambda} {P : Matrix κ ι Lambda}
  {Q0 : Matrix ι κ Lambda} {Kr : Matrix (ι ⊕ κ) (ι ⊕ κ) Lambda} {ρ : ι → ℤ} {πr πc : κ → ℤ}

/-- **The kernel derivative's leading form is divisible by `Cd^{2e}`.** -/
theorem kernel_dh_dvd (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) (Cd : Lambda) (e : ℕ)
    (hadj : ∀ c i : ι, ∃ E : Lambda, ρ c % 2 = 0 → ρ i % 2 = 0 →
      ztop (pivW r v) (ρ c - ρ i) ((Matrix.adjugate N) c i) = Cd ^ e * E)
    (hdet : ∃ E : Lambda, ztop (pivW r v) 0 N.det = Cd ^ e * E) (x y : κ) :
    Cd ^ (2 * e) ∣ ztop (pivW r v) (c0 + πr x - πc y - lam)
      (dh tg (kernelNum N Q0 P N.det Kr x y)) := by
  rw [G.ztop_dh_kernelNum x y]
  refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
  obtain ⟨E1, h1⟩ := ellNum_top_div G Cd e hadj hdet x a
  obtain ⟨E2, h2⟩ := uNum_top_div G Cd e hadj hdet y b
  have := mul_dvd_mul (Dvd.intro _ h1.symm) (Dvd.intro _ h2.symm)
  rw [← pow_add, ← two_mul] at this
  rw [mul_right_comm]
  exact this.mul_right _

end kernelDvd

section sourceKernelDvd

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV in
/-- **The kernel derivative of the actual source.**  `C^{2M}` divides the leading form at weight
`2 (q + d) = 2 M + 2 x - 2 y - 2 L₀`. -/
theorem e_kernel_dh_dvd [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w) (x y : Fin (betaX V).card) :
    jtDet hh (cutBm μ) (cutCm μ) ^ (2 * span V) ∣
      ztop (pivW μ.period μ.width)
        (2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ) - 2 * L0)
        (dh n (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y)) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsB, ht0, ht, htC⟩ := eHyps hl hc hph hW
  have hdat := ordinaryNativeData hl hc hph hW
  obtain ⟨G, hadj, hdet, -⟩ := native_channel_bundle hdat hr (span V) rfl
    (eCM_card hl hc hph hW V) hs0 hs ht0 ht hw0 hwv (fun a => portXs_le hV a)
    (fun b => portYs_le hV b) n L0 hL hn
  have := kernel_dh_dvd G (jtDet hh (cutBm μ) (cutCm μ)) (span V) hadj hdet x y
  exact this

end sourceKernelDvd

end SkewRibbonRecognition
