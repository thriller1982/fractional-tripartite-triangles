module

import Mathlib.Tactic
public import Tripartite.CirculationProof

open scoped BigOperators

namespace FractionalTripartite

open DirectedTriangles

/-- A directed edge records its initial part, its tail index and its head
index (in the next part, cyclically). -/
public abbrev PartEdge {n : ℕ} (M : Fin 3 → Fin n → Fin n → Bool) :=
  {e : Fin 3 × Fin n × Fin n // M e.1 e.2.1 e.2.2 = true}

/-- A triangle records one index in each part and the presence of all three arcs. -/
public abbrev PartTriangle {n : ℕ} (M : Fin 3 → Fin n → Fin n → Bool) :=
  {t : Fin 3 → Fin n // ∀ i, M i (t i) (t (i+1)) = true}

noncomputable section
open Classical

private theorem cyclic_back : ∀ i : Fin 3, i+2+1=i := by decide

private theorem cyclic_cases : ∀ i j : Fin 3, j=i ∨ j=i+1 ∨ j=i+2 := by decide

private theorem fin3_ext_from_cyclic {A : Type*} (f g : Fin 3 → A) (i : Fin 3)
    (h0 : f i = g i) (h1 : f (i+1) = g (i+1)) (h2 : f (i+2) = g (i+2)) :
    f = g := by
  funext j
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1 | exact h2

@[expose] public def model {n : ℕ} (M : Fin 3 → Fin n → Fin n → Bool) :
    DirectedTriangles (Fin 3 × Fin n) (PartEdge M) (PartTriangle M) where
  tail e := (e.val.1,e.val.2.1)
  head e := (e.val.1+1,e.val.2.2)
  vertex t i := (i,t.val i)
  vertex_injective t _ _ h := congrArg Prod.fst h
  edge t i := ⟨(i,t.val i,t.val (i+1)), t.property i⟩
  edge_injective t _ _ h := congrArg (fun e : PartEdge M => e.val.1) h
  tail_edge _ _ := rfl
  head_edge _ _ := rfl
  completionUnique := by
    rintro e ⟨t,i⟩ ht ⟨u,j⟩ hu h
    have he := ht.trans hu.symm
    have hij : i=j := congrArg (fun e : PartEdge M => e.val.1) he
    subst j
    have h1 : t.val i = u.val i := congrArg (fun e : PartEdge M => e.val.2.1) he
    have h2 : t.val (i+1) = u.val (i+1) := congrArg (fun e : PartEdge M => e.val.2.2) he
    have h3 : t.val (i+2) = u.val (i+2) := congrArg Prod.snd h
    have : t=u := Subtype.ext (fin3_ext_from_cyclic _ _ i h1 h2 h3)
    subst u
    rfl

@[expose] public def completeThird {n : ℕ} (i : Fin 3) (a b c : Fin n) (j : Fin 3) : Fin n :=
  if j=i then a else if j=i+1 then b else c

@[simp] public theorem completeThird_zero {n : ℕ} (i : Fin 3) (a b c : Fin n) :
    completeThird i a b c i = a := by simp [completeThird]

@[simp] public theorem completeThird_one {n : ℕ} (i : Fin 3) (a b c : Fin n) :
    completeThird i a b c (i+1) = b := by
  fin_cases i <;> simp [completeThird]

@[simp] public theorem completeThird_two {n : ℕ} (i : Fin 3) (a b c : Fin n) :
    completeThird i a b c (i+2) = c := by
  fin_cases i <;> simp [completeThird]

public def completionEquiv {n : ℕ} {M : Fin 3 → Fin n → Fin n → Bool}
    (e : PartEdge M) :
    (model M).Occ e ≃
      {c : Fin n // M (e.val.1+1) e.val.2.2 c = true ∧ M (e.val.1+2) c e.val.2.1 = true} := by
  let ⟨⟨i,a,b⟩,he⟩ := e
  refine {
    toFun := ?_
    invFun := ?_
    left_inv := ?_
    right_inv := ?_
  }
  · intro p
    refine ⟨p.val.1.val (i+2), ?_⟩
    rcases p with ⟨⟨t,j⟩,hj⟩
    have hj' : j=i := congrArg (fun e : PartEdge M => e.val.1) hj
    subst j
    have ha : t.val i=a := congrArg (fun e : PartEdge M => e.val.2.1) hj
    have hb : t.val (i+1)=b := congrArg (fun e : PartEdge M => e.val.2.2) hj
    constructor
    · simpa [hb, add_assoc] using t.property (i+1)
    · have h := cyclic_back i
      simpa [ha,h] using t.property (i+2)
  · rintro ⟨c,hbc,hca⟩
    let t := completeThird i a b c
    have ht (j : Fin 3) : M j (t j) (t (j+1)) = true := by
      have h := cyclic_back i
      have hj := cyclic_cases i j
      rcases hj with rfl | rfl | rfl
      · simpa [t] using he
      · simpa [t, add_assoc] using hbc
      · simpa [h,t] using hca
    refine ⟨(⟨t,ht⟩,i),Subtype.ext ?_⟩
    simp [model,t]
  · rintro ⟨⟨t,j⟩,hj⟩
    have hj' : j=i := congrArg (fun e : PartEdge M => e.val.1) hj
    subst j
    have ha : t.val i=a := congrArg (fun e : PartEdge M => e.val.2.1) hj
    have hb : t.val (i+1)=b := congrArg (fun e : PartEdge M => e.val.2.2) hj
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change completeThird i a b (t.val (i+2)) = t.val
      apply fin3_ext_from_cyclic _ _ i
      · simpa using ha.symm
      · simpa using hb.symm
      · exact completeThird_two i a b _
    · rfl
  · intro c
    apply Subtype.ext
    exact completeThird_two i a b c.val

public theorem model_tail {n : ℕ} (M : Fin 3 → Fin n → Fin n → Bool)
    (i : Fin 3) (a : Fin n) :
    (model M).tailSum (fun _ => 1) (i,a) =
      ∑ b, (if M i a b then 1 else 0 : ℝ) := by
  classical
  unfold tailSum
  trans (∑ e : PartEdge M, if (e.val.1,e.val.2.1) = (i,a) then (1:ℝ) else 0)
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : (e.val.1,e.val.2.1) = (i,a) <;> simp [model, h]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun e : Fin 3 × Fin n × Fin n =>
    M e.1 e.2.1 e.2.2 = true)) (by simp) (fun e => if (e.1,e.2.1) = (i,a) then (1:ℝ) else 0)]
  rw [Finset.sum_filter]
  simp only [Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin 3, if j=i then ∑ b : Fin n, if M i a b then (1:ℝ) else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j
        simp only [true_and, ite_true]
        calc
          _ = ∑ z : Fin n, if z=a then ∑ b : Fin n, if M i a b then (1:ℝ) else 0 else 0 := by
            apply Finset.sum_congr rfl
            intro z _
            by_cases hz : z=a
            · subst z
              simp
            · simp [hz]
          _ = _ := by simp
      · simp [hj]
    _ = _ := by simp

public theorem model_head {n : ℕ} (M : Fin 3 → Fin n → Fin n → Bool)
    (i : Fin 3) (a : Fin n) :
    (model M).headSum (fun _ => 1) (i+1,a) =
      ∑ b, (if M i b a then 1 else 0 : ℝ) := by
  classical
  unfold headSum
  trans (∑ e : PartEdge M, if (e.val.1+1,e.val.2.2) = (i+1,a) then (1:ℝ) else 0)
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : (e.val.1+1,e.val.2.2) = (i+1,a) <;> simp [model, h]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun e : Fin 3 × Fin n × Fin n =>
    M e.1 e.2.1 e.2.2 = true)) (by simp) (fun e => if (e.1+1,e.2.2) = (i+1,a) then (1:ℝ) else 0)]
  rw [Finset.sum_filter]
  simp only [Prod.mk.injEq, add_right_cancel_iff]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin 3, if j=i then ∑ b : Fin n, if M i b a then (1:ℝ) else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j
        simp only [true_and, ite_true]
        apply Finset.sum_congr rfl
        intro b _
        calc
          _ = ∑ z : Fin n, if z=a then (if M i b z then (1:ℝ) else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro z _
            by_cases hz : z=a <;> simp [hz]
          _ = _ := by simp
      · simp [hj]
    _ = _ := by simp

public theorem common_bound {n : ℕ} (P Q : Fin n → Bool) :
    (∑ c, (if P c then 1 else 0 : ℝ)) +
      (∑ c, (if Q c then 1 else 0 : ℝ)) - n ≤
      ∑ c, (if P c && Q c then 1 else 0 : ℝ) := by
  calc
    _ = ∑ c, ((if P c then 1 else 0 : ℝ)+(if Q c then 1 else 0 : ℝ)-1) := by
      simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun c _ => by cases P c <;> cases Q c <;> norm_num

public theorem model_count {n : ℕ} {M : Fin 3 → Fin n → Fin n → Bool}
    (e : PartEdge M) :
    (Nat.card ((model M).Occ e) : ℝ) =
      ∑ c, (if M (e.val.1+1) e.val.2.2 c && M (e.val.1+2) c e.val.2.1 then 1 else 0 : ℝ) := by
  rw [Nat.card_congr (completionEquiv e), Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  cases M (e.val.1+1) e.val.2.2 c <;> cases M (e.val.1+2) c e.val.2.1 <;> norm_num

@[expose] public def unrestrict {n : ℕ} {M : Fin 3 → Fin n → Fin n → Bool}
    (w : PartTriangle M → ℝ) (p : Fin 3 → Fin n) : ℝ :=
  if h : ∀ i, M i (p i) (p (i+1)) = true then w ⟨p,h⟩ else 0

public theorem unrestrict_sum {n : ℕ} {M : Fin 3 → Fin n → Fin n → Bool}
    (w : PartTriangle M → ℝ) (i : Fin 3) (a b : Fin n) :
    (∑ c, unrestrict w (completeThird i a b c)) =
      if h : M i a b = true then (model M).edgeLoad w ⟨(i,a,b),h⟩ else 0 := by
  let : DecidableEq (PartEdge M) := Classical.decEq _
  have htest (c : Fin n) :
      (∀ j, M j (completeThird i a b c j) (completeThird i a b c (j+1)) = true) ↔
      M i a b = true ∧ M (i+1) b c = true ∧ M (i+2) c a = true := by
    have h := cyclic_back i
    constructor
    · intro ht
      exact ⟨by simpa using ht i, by simpa [add_assoc] using ht (i+1), by simpa [h] using ht (i+2)⟩
    · rintro ⟨ha,hb,hc⟩ j
      have hj := cyclic_cases i j
      rcases hj with rfl | rfl | rfl
      · simpa using ha
      · simpa [add_assoc] using hb
      · simpa [h] using hc
  by_cases he : M i a b = true
  · rw [dite_eq_left he, edgeLoad_occ]
    let e : PartEdge M := ⟨(i,a,b),he⟩
    rw [Fintype.sum_equiv (completionEquiv e) (fun p => w p.val.1)
      (fun c => unrestrict w (completeThird i a b c.val)) (fun p => by
      have h := (completionEquiv e).left_inv p
      have hp := congrArg (fun u : (model M).Occ e => w u.val.1) h.symm
      have hq := ((completionEquiv e).symm ((completionEquiv e) p)).val.1.property
      have hq' : ∀ j, M j (completeThird i a b ((completionEquiv e) p).val j)
          (completeThird i a b ((completionEquiv e) p).val (j+1)) = true := hq
      rw [unrestrict, dite_eq_left hq']
      exact hp)]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun c : Fin n =>
      M (i+1) b c = true ∧ M (i+2) c a = true)) (by simp [e])
      (fun c => unrestrict w (completeThird i a b c)), Finset.sum_filter]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : M (i+1) b c = true ∧ M (i+2) c a = true
    · simp [hc]
    · have hn : ¬ ∀ j, M j (completeThird i a b c j) (completeThird i a b c (j+1)) = true :=
        fun h => hc ((htest c).1 h).2
      simp [hc, unrestrict, hn]
  · rw [dite_eq_right he]
    apply Finset.sum_eq_zero
    intro c _
    have hn : ¬ ∀ j, M j (completeThird i a b c j) (completeThird i a b c (j+1)) = true :=
      fun h => he ((htest c).1 h).1
    simp [unrestrict,hn]

end

end FractionalTripartite
