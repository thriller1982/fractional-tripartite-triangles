module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace FractionalTripartite

/-- The main theorem of Liu's preprint, at the exact endpoint (3n/4).
The three Boolean matrices encode the edges between the three pairs of parts.
The three equality hypotheses express local triangle divisibility. The weight
vanishes on triples that are not triangles, and each present edge receives one. -/
public theorem fractional_decomposition
    (n : ℕ) (AB BC CA : Fin n → Fin n → Bool)
    (balA : ∀ a, (∑ b, (if AB a b then 1 else 0 : ℕ)) =
                   ∑ c, (if CA c a then 1 else 0 : ℕ))
    (balB : ∀ b, (∑ c, (if BC b c then 1 else 0 : ℕ)) =
                   ∑ a, (if AB a b then 1 else 0 : ℕ))
    (balC : ∀ c, (∑ a, (if CA c a then 1 else 0 : ℕ)) =
                   ∑ b, (if BC b c then 1 else 0 : ℕ))
    (degA : ∀ a, 3 * n ≤ 4 * ∑ b, (if AB a b then 1 else 0 : ℕ))
    (degB : ∀ b, 3 * n ≤ 4 * ∑ c, (if BC b c then 1 else 0 : ℕ))
    (degC : ∀ c, 3 * n ≤ 4 * ∑ a, (if CA c a then 1 else 0 : ℕ)) :
    ∃ w : Fin n → Fin n → Fin n → ℝ,
      (∀ a b c, 0 ≤ w a b c) ∧
      (∀ a b c, (! (AB a b && BC b c && CA c a)) = true → w a b c = 0) ∧
      (∀ a b, (∑ c, w a b c) = if AB a b then 1 else 0) ∧
      (∀ b c, (∑ a, w a b c) = if BC b c then 1 else 0) ∧
      (∀ c a, (∑ b, w a b c) = if CA c a then 1 else 0) := by
  sorry

end FractionalTripartite
