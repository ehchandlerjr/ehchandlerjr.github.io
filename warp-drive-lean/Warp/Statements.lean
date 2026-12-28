import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Definitions and target statements

This file has no proofs and no axioms.  Each target theorem is written as a `Prop`,
so everything it assumes is visible here.  The proofs are in the other files.

`n` indexes the spatial directions; the physical case is `n = Fin 3`.
Time does not appear: every statement is about one instant, so the shift may depend on time.
-/

open Matrix MeasureTheory

namespace Warp

/-- A flat spatial slice, with one coordinate for each element of `n`. -/
abbrev Space (n : Type*) := EuclideanSpace ℝ n

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `A x i j` really is `∂ᵢ βⱼ` at `x`.  This is stated with "has derivative" rather than with a
derivative operator, so it is false (not silently zero) wherever a partial derivative is missing. -/
def HasShiftGradient (β : Space n → n → ℝ) (A : Space n → Matrix n n ℝ) : Prop :=
  ∀ x i j, HasLineDerivAt ℝ (fun y => β y j) (A x i j) x (EuclideanSpace.single i 1)

/-- Extrinsic curvature `K = (A + Aᵀ) / (2N)`, for lapse `N` and shift gradient `A`, when the
spatial metric is constant in time.  The overall sign is a convention: see `hamiltonian_neg`. -/
noncomputable def extrinsicCurvature (N : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / (2 * N)) • (A + Aᵀ)

/-- `R + K² - K_ij K^ij`, with components taken in an orthonormal frame. -/
def hamiltonian (R : ℝ) (K : Matrix n n ℝ) : ℝ :=
  R + (trace K) ^ 2 - trace (K * Kᵀ)

/-- The Hamiltonian constraint `2 κ ρ = R + K² - K_ij K^ij`.  This is what is meant by
"`ρ` is the energy density seen by Eulerian observers".  It is a hypothesis, not an axiom. -/
def IsEulerianDensity (κ : ℝ) (R N : Space n → ℝ) (A : Space n → Matrix n n ℝ)
    (ρ : Space n → ℝ) : Prop :=
  ∀ x, 2 * κ * ρ x = hamiltonian (R x) (extrinsicCurvature (N x) (A x))

/-- `|curl β|²` in any dimension; `curlSq_fin_three` checks it against the usual curl. -/
noncomputable def curlSq (A : Matrix n n ℝ) : ℝ :=
  (1 / 2) * trace ((A - Aᵀ) * (A - Aᵀ)ᵀ)

/-- A shift pointing along the single direction `a`. -/
def shiftAlong (a : n) (b : Space n → ℝ) : Space n → n → ℝ :=
  fun x j => if j = a then b x else 0

variable (n)

/-- **Theorem 1.**  Flat slices (`R = 0`), unit lapse (`N = 1`), shift along one direction `a`:
`2 κ ρ = -½ ∑_{i ≠ a} (∂ᵢ b)²`. -/
def Theorem1 : Prop :=
  ∀ (κ : ℝ) (a : n) (b : Space n → ℝ) (A : Space n → Matrix n n ℝ) (ρ : Space n → ℝ),
    HasShiftGradient (shiftAlong a b) A →
    IsEulerianDensity κ (fun _ => 0) (fun _ => 1) A ρ →
    ∀ x, 2 * κ * ρ x = -(1 / 2) * ∑ i ∈ Finset.univ.erase a, (A x i a) ^ 2

/-- **Theorem 2** (compact support version).  Flat slices, unit lapse, any `C²` shift that
vanishes outside a bounded region: `2 κ ∫ρ = -½ ∫ |curl β|²`.  Integrability is part of the
conclusion, so neither integral can be a disguised "undefined = 0". -/
def Theorem2 : Prop :=
  ∀ (κ : ℝ) (β : Space n → n → ℝ) (A : Space n → Matrix n n ℝ) (ρ : Space n → ℝ),
    (∀ j, ContDiff ℝ 2 fun x => β x j) →
    (∀ j, HasCompactSupport fun x => β x j) →
    HasShiftGradient β A →
    IsEulerianDensity κ (fun _ => 0) (fun _ => 1) A ρ →
    Integrable (fun x => 2 * κ * ρ x) ∧ Integrable (fun x => curlSq (A x)) ∧
      2 * κ * ∫ x, ρ x = -(1 / 2) * ∫ x, curlSq (A x)

/-- **Theorem 2, consequence.**  If also `κ > 0`, the total energy is `≤ 0`; and if `ρ ≥ 0`
everywhere, then `ρ = 0` everywhere.  This does not say that spacetime is flat. -/
def Theorem2Consequence : Prop :=
  ∀ (κ : ℝ) (β : Space n → n → ℝ) (A : Space n → Matrix n n ℝ) (ρ : Space n → ℝ),
    0 < κ →
    (∀ j, ContDiff ℝ 2 fun x => β x j) →
    (∀ j, HasCompactSupport fun x => β x j) →
    HasShiftGradient β A →
    IsEulerianDensity κ (fun _ => 0) (fun _ => 1) A ρ →
    ∫ x, ρ x ≤ 0 ∧ ((∀ x, 0 ≤ ρ x) → ∀ x, ρ x = 0)

end Warp
