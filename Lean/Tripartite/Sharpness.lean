module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators

namespace FractionalTripartite

/-- Two equal halves of size `2*q+2`. Each of the three parts has this type. -/
public abbrev HalfPart (q : ℕ) := Bool × Fin (2*q+2)

noncomputable section

/-- All opposite-half pairs are edges. Within each half, cyclic differences
in the initial interval of length `q` give the `q` matching edges per vertex. -/
@[expose] public def halfEdge {q : ℕ} (a b : HalfPart q) : Bool :=
  decide (a.1 ≠ b.1 ∨ (b.2-a.2).val < q)

private theorem count_small (q : ℕ) :
    (∑ b : Fin (2*q+2), if b.val < q then 1 else 0 : ℕ) = q := by
  let f : Fin q ≃ {b : Fin (2*q+2) // b.val < q} :=
    { toFun := fun b => ⟨⟨b.val, by omega⟩, b.isLt⟩
      invFun := fun b => ⟨b.val.val,b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr f
  rw [Fintype.card_fin, Fintype.card_subtype, Finset.card_filter] at h
  exact h.symm

private theorem count_out {q : ℕ} (a : Fin (2*q+2)) :
    (∑ b, if (b-a).val < q then 1 else 0 : ℕ) = q := by
  calc
    _ = ∑ b : Fin (2*q+2), if b.val < q then 1 else 0 :=
      Fintype.sum_equiv (Equiv.subRight a) (fun b => if (b-a).val < q then 1 else 0)
        (fun b => if b.val < q then 1 else 0) (fun _ => rfl)
    _ = _ := count_small q

private theorem count_in {q : ℕ} (a : Fin (2*q+2)) :
    (∑ b, if (a-b).val < q then 1 else 0 : ℕ) = q := by
  calc
    _ = ∑ b : Fin (2*q+2), if b.val < q then 1 else 0 :=
      Fintype.sum_equiv (Equiv.subLeft a) (fun b => if (a-b).val < q then 1 else 0)
        (fun b => if b.val < q then 1 else 0) (fun _ => rfl)
    _ = _ := count_small q

public theorem half_regular (q : ℕ) (a : HalfPart q) :
    (∑ b, (if halfEdge a b then 1 else 0 : ℕ)) = 3*q+2 ∧
    (∑ b, (if halfEdge b a then 1 else 0 : ℕ)) = 3*q+2 := by
  rcases a with ⟨h,a⟩
  constructor <;> rw [Fintype.sum_prod_type, Fintype.sum_bool]
  · cases h <;> simp [-Finset.sum_boole, halfEdge, count_out] <;> omega
  · cases h <;> simp [-Finset.sum_boole, halfEdge, count_in] <;> omega

public theorem half_partSize (q : ℕ) : Fintype.card (HalfPart q) = 4*q+4 := by
  simp [HalfPart]
  omega

private def charge {q : ℕ} (a b : HalfPart q) : ℝ := if a.1 = b.1 then -2 else 1

private theorem charge_triangle {q : ℕ} (a b c : HalfPart q) :
    charge a b + charge b c + charge c a ≤ 0 := by
  rcases a with ⟨ha,a⟩
  rcases b with ⟨hb,b⟩
  rcases c with ⟨hc,c⟩
  cases ha <;> cases hb <;> cases hc <;> norm_num [charge]

private theorem signed_row {q : ℕ} (a : HalfPart q) :
    (∑ b, charge a b * (if halfEdge a b then 1 else 0 : ℝ)) = 2 := by
  have hcount : (∑ b : Fin (2*q+2), if (b-a.2).val < q then 1 else 0 : ℝ) = q := by
    have h := congrArg (Nat.cast (R := ℝ)) (count_out a.2)
    rw [Nat.cast_sum] at h
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h
  have hweighted : (∑ b : Fin (2*q+2), if (b-a.2).val < q then (-2:ℝ) else 0) =
      -2*(q:ℝ) := by
    rw [← hcount, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    split <;> norm_num
  rcases a with ⟨h,a⟩
  change (∑ b : Fin (2*q+2), if (b-a).val < q then (-2:ℝ) else 0) = -2*(q:ℝ) at hweighted
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases h <;> simp [charge, halfEdge, hweighted]

/-- The regular two-half example has no fractional triangle decomposition.
For these graphs the part sizes and partite degrees are `4*q+4` and
`3*q+2`, respectively, so the densities tend to `3/4` from below. -/
public theorem half_obstruction (q : ℕ) :
    ¬ ∃ w : HalfPart q → HalfPart q → HalfPart q → ℝ,
      (∀ a b c, 0 ≤ w a b c) ∧
      (∀ a b, (∑ c, w a b c) = if halfEdge a b then 1 else 0) ∧
      (∀ b c, (∑ a, w a b c) = if halfEdge b c then 1 else 0) ∧
      (∀ c a, (∑ b, w a b c) = if halfEdge c a then 1 else 0) := by
  rintro ⟨w,hw,hAB,hBC,hCA⟩
  let F : ℝ := ∑ a : HalfPart q, ∑ b, charge a b * (if halfEdge a b then 1 else 0)
  have hf : 0 < F := by
    simp only [F, signed_row, Finset.sum_const, Finset.card_univ]
    simp [HalfPart]
    positivity
  have h₁ : (∑ a, ∑ b, ∑ c, charge a b * w a b c) = F := by
    simp only [F, ← Finset.mul_sum, hAB]
  have h₂ : (∑ a, ∑ b, ∑ c, charge b c * w a b c) = F := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hBC]
  have h₃ : (∑ a, ∑ b, ∑ c, charge c a * w a b c) = F := by
    conv_lhs =>
      arg 2; intro a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [F, ← Finset.mul_sum, hCA]
  have hn :
      (∑ a, ∑ b, ∑ c, (charge a b + charge b c + charge c a) * w a b c) ≤ 0 :=
    Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => Finset.sum_nonpos fun c _ =>
      mul_nonpos_of_nonpos_of_nonneg (charge_triangle _ _ _) (hw a b c)
  simp only [add_mul, Finset.sum_add_distrib, h₁, h₂, h₃] at hn
  linarith

end

end FractionalTripartite
