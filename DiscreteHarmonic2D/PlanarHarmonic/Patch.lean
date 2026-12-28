import PlanarHarmonic.LocalCosine
import PlanarHarmonic.Rectangle

/-! Common scales for the local estimates and their rectangular sums. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Critical Finset

def sqMass (g : Field) (s : ℕ) : ℝ := ∑ z ∈ diamond s, (g z)^2

structure Collar (K u b θ ψ : ℝ) (r : ℕ) : Prop where
  first : ∀ (g : Field), Equation u b g → ∀ s : ℕ, sqMass (err e₁ (cos θ) g) s ≤
    (K*|sin θ|/r)^2 * sqMass g (s+r/20)
  second : ∀ (g : Field), Equation u b g → ∀ s : ℕ, sqMass (err e₂ (cos ψ) g) s ≤
    (K*|sin θ|/r)^2 * sqMass g (s+r/20)
  gradient : ∀ (g : Field), Equation u b g → ∀ s : ℕ, sqMass (drift g) s ≤
    (K*|sin θ|)^2 * sqMass g (s+r/20)

structure Iterated (K θ ψ : ℝ) (r : ℕ) (g : Field) (U : ℝ) : Prop where
  base : sqMass g (3*r) ≤ U^2
  grad : sqMass (drift g) (3*r) ≤ (K*|sin θ| *U)^2
  x : sqMass (err e₁ (cos θ) g) (3*r) ≤ (K*|sin θ|/r*U)^2
  y : sqMass (err e₂ (cos ψ) g) (3*r) ≤ (K*|sin θ|/r*U)^2
  plus : sqMass (fun z => err e₁ (cos θ) g (z+e₁)) (3*r) ≤ (K*|sin θ|/r*U)^2
  minus : sqMass (fun z => err e₁ (cos θ) g (z-e₁)) (3*r) ≤ (K*|sin θ|/r*U)^2
  dx : sqMass (err e₁ (cos θ) (drift g)) (3*r) ≤ (K*|sin θ|/r*(K*|sin θ| *U))^2
  dy : sqMass (err e₂ (cos ψ) (drift g)) (3*r) ≤ (K*|sin θ|/r*(K*|sin θ| *U))^2

end PlanarHarmonic.Packet
