import Mathlib

open Matrix Filter
open scoped BigOperators ComplexOrder MatrixOrder Topology

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (G : Type) [Group G] [Fintype G]
    (u : G →* unitary (Matrix (Fin d) (Fin d) ℂ))
    (ρ₀ ρ₁ : Matrix (Fin d) (Fin d) ℂ),
    ρ₀.PosSemidef → Matrix.trace ρ₀ = 1 →
    ρ₁.PosSemidef → Matrix.trace ρ₁ = 1 →
    (∀ g : G,
      (u g : Matrix (Fin d) (Fin d) ℂ) * ρ₁ *
        (u g : Matrix (Fin d) (Fin d) ℂ).conjTranspose = ρ₁) →
    let tensorPower (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
        Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
      fun x y => ∏ j, A (x j) (y j)
    let twirlPower (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
        Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G,
        tensorPower (u g : Matrix (Fin d) (Fin d) ℂ) n *
          tensorPower A n *
          (tensorPower (u g : Matrix (Fin d) (Fin d) ℂ) n).conjTranspose
    let spectralPower {ι : Type} [Fintype ι] [DecidableEq ι]
        (A : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
      cfc (fun t : ℝ => if t = 0 then 0 else t ^ s) A
    let traceOverlap {ι : Type} [Fintype ι] [DecidableEq ι]
        (A B : Matrix ι ι ℂ) (s : ℝ) : ℝ :=
      (Matrix.trace (spectralPower A s * spectralPower B (1 - s))).re
    let normalizedLog (n : ℕ) (t : ℝ) : EReal :=
      if t = 0 then ⊥ else ((Real.log t / (n : ℝ) : ℝ) : EReal)
    ∀ s : ℝ,
      let normalizedLogs : ℕ → EReal :=
        fun n => normalizedLog (n + 1)
          (traceOverlap (twirlPower ρ₀ (n + 1)) (twirlPower ρ₁ (n + 1)) s)
      let unrestricted : EReal := normalizedLog 1 (traceOverlap ρ₀ ρ₁ s)
      (s ∈ Set.Icc (0 : ℝ) 2 ∨ ∃ limit : EReal, Tendsto normalizedLogs atTop (𝓝 limit)) →
        Tendsto normalizedLogs atTop (𝓝 unrestricted)
