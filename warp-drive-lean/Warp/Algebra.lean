import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Layers 1 and 2: algebra and order

No calculus, no geometry, no physics.  `A` is just a square matrix.
-/

open Matrix

namespace Warp

variable {n R : Type*} [Fintype n]

/-- **Layer 1.**  The core identity, over a ring that need be neither commutative,
nor associative, nor unital.  (`4 •` is repeated addition: such a ring has no numeral `4`.) -/
theorem warp_core_nonassoc [NonUnitalNonAssocRing R] (A : Matrix n n R) :
    4 • (trace A * trace A) - trace ((A + Aᵀ) * (A + Aᵀ))
      = 4 • (trace A * trace A - trace (A * A)) - trace ((A - Aᵀ) * (A - Aᵀ)ᵀ) := by
  have h : trace (Aᵀ * Aᵀ) = trace (A * A) := trace_transpose_mul A A
  simp only [transpose_sub, transpose_transpose, add_mul, mul_add, sub_mul, mul_sub,
    trace_add, trace_sub, h]
  abel

/-- Layer 1 exactly as drafted in the handoff: the commutative special case. -/
theorem warp_core [CommRing R] (A : Matrix n n R) :
    4 * (trace A) ^ 2 - trace ((A + Aᵀ) * (A + Aᵀ))
      = 4 * ((trace A) ^ 2 - trace (A * A)) - trace ((A - Aᵀ) * (A - Aᵀ)ᵀ) := by
  simpa [nsmul_eq_mul, sq] using warp_core_nonassoc A

/-- Second formulation of `trace (M * Mᵀ)`: the sum of the squares of the entries. -/
theorem trace_mul_transpose_self [NonUnitalNonAssocSemiring R] (M : Matrix n n R) :
    trace (M * Mᵀ) = ∑ i, ∑ j, M i j * M i j := rfl

/-- **Layer 2.**  `trace (M * Mᵀ)` is a sum of squares, hence nonnegative. -/
theorem trace_mul_transpose_self_nonneg [Semiring R] [LinearOrder R] [ExistsAddOfLE R]
    [PosMulMono R] [AddLeftMono R] (M : Matrix n n R) :
    0 ≤ trace (M * Mᵀ) := by
  rw [trace_mul_transpose_self]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

end Warp
