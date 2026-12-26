module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Solution
import Mathlib.Tactic
import Tripartite.Sharpness

open scoped BigOperators

namespace FractionalTripartite

noncomputable section

/-- The paper's degree condition and conclusion at a single part size.
Local balance makes it enough to test the three outgoing degrees. -/
@[expose] public def SufficientAt (c : ℝ) (n : ℕ) : Prop :=
  ∀ (AB BC CA : Fin n → Fin n → Bool),
    (∀ a, (∑ b, (if AB a b then 1 else 0 : ℕ)) =
          ∑ z, (if CA z a then 1 else 0 : ℕ)) →
    (∀ b, (∑ z, (if BC b z then 1 else 0 : ℕ)) =
          ∑ a, (if AB a b then 1 else 0 : ℕ)) →
    (∀ z, (∑ a, (if CA z a then 1 else 0 : ℕ)) =
          ∑ b, (if BC b z then 1 else 0 : ℕ)) →
    (∀ a, c * n ≤ (Nat.cast (R := ℝ) (∑ b, (if AB a b then 1 else 0 : ℕ)))) →
    (∀ b, c * n ≤ (Nat.cast (R := ℝ) (∑ z, (if BC b z then 1 else 0 : ℕ)))) →
    (∀ z, c * n ≤ (Nat.cast (R := ℝ) (∑ a, (if CA z a then 1 else 0 : ℕ)))) →
    ∃ w : Fin n → Fin n → Fin n → ℝ,
      (∀ a b z, 0 ≤ w a b z) ∧
      (∀ a b z, (! (AB a b && BC b z && CA z a)) = true → w a b z = 0) ∧
      (∀ a b, (∑ z, w a b z) = if AB a b then 1 else 0) ∧
      (∀ b z, (∑ a, w a b z) = if BC b z then 1 else 0) ∧
      (∀ z a, (∑ b, w a b z) = if CA z a then 1 else 0)

/-- Constants that guarantee a decomposition for all sufficiently large part sizes. -/
@[expose] public def sufficientConstants : Set ℝ :=
  {c | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SufficientAt c n}

/-- The asymptotic fractional threshold defined in the paper. -/
@[expose] public def fractionalThreshold : ℝ := sInf sufficientConstants

public theorem endpoint_sufficient (n : ℕ) : SufficientAt (3/4) n := by
  intro AB BC CA balA balB balC hA hB hC
  have scale (d : ℕ) (h : (3/4 : ℝ) * n ≤ d) : 3*n ≤ 4*d := by
    have h' : (3 : ℝ) * n ≤ 4 * d := by linarith
    exact_mod_cast h'
  exact fractional_decomposition n AB BC CA balA balB balC
    (fun a => scale _ (hA a)) (fun b => scale _ (hB b)) (fun z => scale _ (hC z))

/-- Relabel the two-half obstruction on the same finite type used by SufficientAt. -/
private theorem half_fails (q : ℕ) (c : ℝ)
    (hd : c * (↑(4*q+4 : ℕ) : ℝ) ≤ ↑(3*q+2 : ℕ)) :
    ¬ SufficientAt c (4*q+4) := by
  let e : HalfPart q ≃ Fin (4*q+4) := Fintype.equivFinOfCardEq (half_partSize q)
  let R := fun x y => halfEdge (e.symm x) (e.symm y)
  have row (x) : (∑ y, (if R x y then 1 else 0 : ℕ)) = 3*q+2 := by
    exact (e.symm.sum_comp (fun b => if halfEdge (e.symm x) b then (1 : ℕ) else 0)).trans
      (half_regular q (e.symm x)).1
  have col (x) : (∑ y, (if R y x then 1 else 0 : ℕ)) = 3*q+2 := by
    exact (e.symm.sum_comp (fun b => if halfEdge b (e.symm x) then (1 : ℕ) else 0)).trans
      (half_regular q (e.symm x)).2
  have bal := fun x => (row x).trans (col x).symm
  have deg (x) : c * (↑(4*q+4 : ℕ) : ℝ) ≤ (Nat.cast (R := ℝ) (∑ y, (if R x y then 1 else 0 : ℕ))) := by
    rw [row]
    exact hd
  intro h
  obtain ⟨w, hw, _, ab, bc, ca⟩ := h R R R bal bal bal deg deg deg
  have pull (a b : HalfPart q) (f : Fin (4*q+4) → ℝ)
      (hf : (∑ i, f i) = if R (e a) (e b) then 1 else 0) :
      (∑ i, f (e i)) = if halfEdge a b then 1 else 0 := by
    simpa only [R, Equiv.symm_apply_apply] using (e.sum_comp f).trans hf
  exact half_obstruction q ⟨fun a b z => w (e a) (e b) (e z),
    fun a b z => hw (e a) (e b) (e z),
    fun a b => pull a b (fun i => w (e a) (e b) i) (ab (e a) (e b)),
    fun b z => pull b z (fun i => w i (e b) (e z)) (bc (e b) (e z)),
    fun z a => pull z a (fun i => w (e a) i (e z)) (ca (e z) (e a))⟩

/-- For every smaller constant, counterexamples occur beyond every cutoff.
The degree is exactly one below three quarters of the part size. -/
public theorem arbitrarily_large_obstructions {c : ℝ} (hc : c < 3/4) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ¬ SufficientAt c n := by
  have gap : 0 < 3 - 4*c := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (3 - 4*c))
  let q := k + N
  have hkq : (k : ℝ) ≤ q := by exact_mod_cast (show k ≤ q by unfold q; omega)
  have h : 1 / (3 - 4*c) < (q : ℝ) + 1 := by linarith
  have h' := (div_lt_iff₀ gap).mp h
  refine ⟨4*q+4, by unfold q; omega, half_fails q c ?_⟩
  push_cast
  linarith

/-- The endpoint is attained, and no smaller constant works for all
sufficiently large part sizes. -/
public theorem fractional_threshold_eq : fractionalThreshold = 3/4 := by
  have endpoint : (3/4 : ℝ) ∈ sufficientConstants :=
    ⟨1, fun n _ => endpoint_sufficient n⟩
  have lower : (3/4 : ℝ) ∈ lowerBounds sufficientConstants := by
    rintro c ⟨N, hN⟩
    by_contra! hc
    obtain ⟨n, hn, hbad⟩ := arbitrarily_large_obstructions hc N
    exact hbad (hN n hn)
  exact le_antisymm (csInf_le ⟨_, lower⟩ endpoint) (le_csInf ⟨_, endpoint⟩ lower)

end

end FractionalTripartite
