import PhaseTwo.ManuscriptLatePfSparse

/-! # Corollary 12.2, none of the retained equations can be omitted -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable [CharP K 2]

theorem need_vec (hn : 3 ≤ n) (a : Fin n) (i : Letter n) :
    equation K (.vec i) ∉ ideal K (fun q => retain a q ∧ q ≠ .vec i) := by
  obtain ⟨k,hk,_⟩ := third_pair hn (idx i) (idx i)
  have h : idx i ≠ idx (e k) := by rwa [idx_e]
  refine separate hn trivial (P := edge K i (e k)) (v := fun b => δ K b (f k))
    (alt_edge (fun he => h (congrArg idx he))) (edge_first h) ?_ ?_
  · rw [expr,coupled_vector hk]
    simp [δ]
  rintro t ⟨_,ht⟩ hs
  cases t with
  | coeff _ _ _ => exact False.elim hs
  | mat _ _ _ => rw [expr,edge_square h,Matrix.zero_apply]
  | vec j =>
    rw [expr,coupled_vector hk,δ,ite_eq_right]
    exact fun hj => ht (by rw [hj])

theorem need_mat (hn : 3 ≤ n) (a : Fin n) {i j : Letter n} (hij : i < j)
    (h : ¬(i = e a ∧ j = f a)) :
    equation K (.mat i j hij) ∉ ideal K (fun q => retain a q ∧ q ≠ .mat i j hij) := by
  obtain ⟨k,hi,hj,hk⟩ := select_pair hn a hij h
  refine separate hn trivial (P := edge K i (e k) + edge K j (f k)) (v := 0)
    (coupled_alt hi hj) (coupled_first hi hj) ?_ ?_
  · have he : ¬(i = e k ∧ j = f k) := fun he => hi (by rw [he.1,idx_e])
    rw [expr,coupled_square hi hj,Matrix.add_apply,Matrix.smul_apply,edge_upper hij hij,
      edge_upper (ef_lt k) hij,ite_eq_right he]
    simp
  rintro t ⟨hr,ht⟩ hs
  cases t with
  | coeff _ _ _ => exact False.elim hs
  | vec _ => rw [expr,Matrix.mulVec_zero,Pi.zero_apply]
  | mat u v huv =>
    have he : ¬(u = i ∧ v = j) := by
      rintro ⟨rfl,rfl⟩
      exact ht rfl
    rw [expr,coupled_square hi hj,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      edge_upper hij huv,ite_eq_right he,zero_add,edge_upper (ef_lt k) huv]
    by_cases hp : idx i = idx j
    · rw [hk hp,ite_eq_right hr,mul_zero]
    rw [j_diff hp,zero_mul]

theorem indispensable (hn : 3 ≤ n) (a : Fin n) {q : Eqn n} (hq : retain a q) :
    equation K q ∉ ideal K (fun t => retain a t ∧ t ≠ q) := by
  cases q with
  | vec i => exact need_vec hn a i
  | mat i j h => exact need_mat hn a h hq
  | coeff s hs ht =>
    intro he
    apply necessary_scalar (K := K) (show Wanted n s from hq)
    rw [generic_coeff ht]
    apply Ideal.span_mono _ he
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨q,hq.2,rfl⟩

end
end PhaseTwo.ManuscriptLate.Pf
