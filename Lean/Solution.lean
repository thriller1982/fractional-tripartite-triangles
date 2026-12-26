module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Tripartite.Model

open scoped BigOperators

namespace FractionalTripartite

open DirectedTriangles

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
  classical
  let M (i : Fin 3) := ![AB, BC, CA] i
  let G := model M
  have hN (i : Fin 3) : i+2+1=i := by decide +revert
  have hbalN (i : Fin 3) (a : Fin n) :
      (∑ b, (if M i a b then 1 else 0 : ℕ)) =
        ∑ b, (if M (i+2) b a then 1 else 0 : ℕ) := by
    fin_cases i
    · exact balA a
    · exact balB a
    · exact balC a
  have hdegN (i : Fin 3) (a : Fin n) : 3*n ≤ 4 * ∑ b, (if M i a b then 1 else 0 : ℕ) := by
    fin_cases i
    · exact degA a
    · exact degB a
    · exact degC a
  have hreal (P : Fin n → Bool) :
      (Nat.cast (R := ℝ) (∑ b, (if P b then 1 else 0 : ℕ))) = ∑ b, (if P b then 1 else 0 : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro b _
    cases P b <;> norm_num
  have hbal (i : Fin 3) (a : Fin n) :
      (∑ b, (if M i a b then 1 else 0 : ℝ)) =
        ∑ b, (if M (i+2) b a then 1 else 0 : ℝ) := by
    rw [← hreal (M i a), ← hreal (fun b => M (i+2) b a), hbalN]
  have hdeg (i : Fin 3) (a : Fin n) : 3*(n:ℝ) ≤ 4*∑ b, (if M i a b then 1 else 0 : ℝ) := by
    rw [← hreal (M i a)]
    exact_mod_cast hdegN i a
  have hbc : G.Circulation (fun _ => 1) := by
    rintro ⟨i,a⟩
    have h := model_head M (i+2) a
    rw [hN] at h
    change (model M).tailSum (fun _ => 1) (i,a) = (model M).headSum (fun _ => 1) (i,a)
    rw [model_tail, h, hbal]
  have hbounds (e : PartEdge M) :
      2 * G.tailSum (fun _ => 1) (G.tail e) ≤ 3 * (Nat.card (G.Occ e) : ℝ) ∧
      2 * G.tailSum (fun _ => 1) (G.head e) ≤ 3 * (Nat.card (G.Occ e) : ℝ) := by
    rcases e with ⟨⟨i,a,b⟩,he⟩
    let e : PartEdge M := ⟨(i,a,b), he⟩
    change (2 * (model M).tailSum (fun _ => 1) (i,a) ≤ 3 * (Nat.card ((model M).Occ e) : ℝ)) ∧
      (2 * (model M).tailSum (fun _ => 1) (i+1,b) ≤ 3 * (Nat.card ((model M).Occ e) : ℝ))
    rw [model_tail, model_tail, model_count]
    change (2 * (∑ c, (if M i a c then 1 else 0 : ℝ)) ≤
      3 * ∑ c, (if M (i+1) b c && M (i+2) c a then 1 else 0 : ℝ)) ∧
      (2 * (∑ c, (if M (i+1) b c then 1 else 0 : ℝ)) ≤
      3 * ∑ c, (if M (i+1) b c && M (i+2) c a then 1 else 0 : ℝ))
    have h := common_bound (M (i+1) b) (fun c => M (i+2) c a)
    rw [← hbal i a] at h
    exact ⟨by linarith [hdeg i a,hdeg (i+1) b],
      by linarith [hdeg i a,hdeg (i+1) b]⟩
  obtain ⟨w,hw,hcover⟩ := G.circulation_decomposition hbc
    (fun e => (hbounds e).1) (fun e => (hbounds e).2)
  let out (a b c : Fin n) := unrestrict w (![a,b,c] : Fin 3 → Fin n)
  have cover_cycle (i : Fin 3) (a b : Fin n) :
      (∑ c, unrestrict w (completeThird i a b c)) =
        if M i a b then 1 else 0 := by
    rw [unrestrict_sum]
    split
    · rename_i hh
      simpa [hh] using hcover ⟨(i,a,b),hh⟩
    · simp
  have hs₀ (a b c : Fin n) : completeThird 0 a b c = ![a,b,c] := by
    funext j
    fin_cases j <;> rfl
  have hs₁ (a b c : Fin n) : completeThird 1 b c a = ![a,b,c] := by
    funext j
    fin_cases j <;> rfl
  have hs₂ (a b c : Fin n) : completeThird 2 c a b = ![a,b,c] := by
    funext j
    fin_cases j <;> rfl
  refine ⟨out, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    unfold out unrestrict
    split
    · exact hw _
    · exact le_rfl
  · intro a b c hn
    unfold out unrestrict
    split
    · rename_i htrue
      have h0 : AB a b = true := htrue 0
      have h1 : BC b c = true := htrue 1
      have h2 : CA c a = true := htrue 2
      simp [h0,h1,h2] at hn
    · rfl
  · intro a b
    have h : M 0 a b = AB a b := rfl
    simpa only [hs₀, out, h] using cover_cycle 0 a b
  · intro b c
    have h : M 1 b c = BC b c := rfl
    simpa only [hs₁, out, h] using cover_cycle 1 b c
  · intro c a
    have h : M 2 c a = CA c a := rfl
    simpa only [hs₂, out, h] using cover_cycle 2 c a

end FractionalTripartite
