import CharTwo.VertexCartanEigenspace

/-!
# Lifting a torus eigenvector through the height comparison

For a torus-stable subspace S, a vector that is an eigenvector modulo S
has a representative of that exact weight. We use this for consecutive
steps in the height filtration, so projections may alter the lower
components of a lift but preserve its symbol.
-/

noncomputable section
namespace CharTwo

set_option autoImplicit false

namespace Symbol.Weights.Split

variable {K H Λ V : Type} [Field K] [Group H] [AddCommGroup V] [Module K V]
    {W : Weights K H Λ} {ρ : Action K H V} (s : W.Split ρ)

theorem project_mod {S : Submodule K V} (hs : ∀ t ∈ W.torus, ∀ y ∈ S, ρ t y ∈ S)
    {x : V} {i : Λ} (hx : ∀ t ∈ W.torus, ρ t x - W.χ i t • x ∈ S) :
    s.proj i x - x ∈ S := by
  have aux (j : Λ) (hj : j ≠ i) : s.proj j x ∈ S := by
    obtain ⟨t,ht,hn⟩ := W.separate hj
    have h := s.proj_mem hs (hx t ht) j
    rw [map_sub,map_smul,s.torus_proj ht,← sub_smul] at h
    exact (S.smul_mem_iff (sub_ne_zero.mpr hn)).mp h
  rw [← s.sum_proj x,map_sum,← Finset.sum_sub_distrib]
  refine S.sum_mem fun j _ => ?_
  by_cases h : i = j
  · subst j
    rw [s.proj_same (s.weight_proj i x),sub_self]
    exact S.zero_mem
  rw [s.proj_other h (s.weight_proj j x),zero_sub]
  exact S.neg_mem (aux j (Ne.symm h))

end Symbol.Weights.Split

namespace AffineGroup.Flag.Data.HeightIso

open Vertex
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} [Infinite K]
    {X : G.AlgebraAction R} (e : d.HeightIso X) {μ : F.P}

theorem component_coeff (m : ℤ) (z : d.GrW X) (i : d.Λ) :
    (e.equiv ((d.heightFiltration X).component m z)).val.coeff i =
      if d.height i.val = m then (e.equiv z).val.coeff i else 0 := by
  induction z using (d.heightFiltration X).induction with
  | zero => rw [map_zero,map_zero];split <;> rfl
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Subalgebra.coe_add,Subalgebra.coe_add,
      AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Finsupp.add_apply,
      hx,hy]
    split <;> simp only [add_zero]
  | hom n x =>
    have h := (e.height n ((d.heightFiltration X).term n x)).mpr ⟨x,rfl⟩
    by_cases he : m = n
    · subst n
      rw [Increasing.component_term]
      split
      · rfl
      next hn => exact h i hn
    rw [Increasing.component_other _ he,map_zero]
    split
    · next hm => exact (h i (hm.symm ▸ he)).symm
    rfl

theorem component_weight {z : d.GrW X} (hz : e.equiv z ∈ d.cartanWeight μ) (m : ℤ) :
    e.equiv ((d.heightFiltration X).component m z) ∈ d.cartanWeight μ := by
  apply (d.mem_cartanWeight).mpr
  intro i g hg y
  rw [e.component_coeff]
  split
  · exact d.mem_cartanWeight.mp hz i g hg y
  simp

theorem leading_weight {m : ℤ} {x : R} (hx : x ∈ d.W X.rep m)
    (hw : x ∈ d.weight X.rep μ) : e.equiv (d.leading X m x hx) ∈ d.cartanWeight μ := by
  apply d.mem_cartanWeight.mpr
  intro i g hg y
  rw [← e.action m x hx g i y]
  have ht : (⟨X.act g x,d.W_act X hx g⟩ : (d.heightFiltration X).space m) =
      d.weights.χ μ g • (⟨x,hx⟩ : (d.heightFiltration X).space m) := by
    apply Subtype.ext
    exact (X.act_rep g x).symm.trans (hw g hg)
  unfold leading
  rw [ht,map_smul,map_smul]
  rfl

theorem project_symbol {m : ℤ} {x : R} (hx : x ∈ d.W X.rep m)
    (hw : e.equiv (d.leading X m x hx) ∈ d.cartanWeight μ) :
    ∃ hp : (d.split X.rep).proj μ x ∈ d.W X.rep m,
      d.leading X m ((d.split X.rep).proj μ x) hp = d.leading X m x hx := by
  have hp := (d.split X.rep).proj_mem (S := d.W X.rep m)
    (fun t _ => (d.split X.rep).level_stable m t) hx μ
  refine ⟨hp,((d.heightFiltration X).term_eq_iff ⟨_,hp⟩ ⟨_,hx⟩).mpr ?_⟩
  apply (d.split X.rep).project_mod (S := d.W X.rep (m-1))
    (fun t _ => (d.split X.rep).level_stable _ t) (x := x) (i := μ)
  intro g hg
  rw [X.act_rep]
  apply ((d.heightFiltration X).term_eq_iff ⟨_,d.W_act X hx g⟩
    (d.weights.χ μ g • (⟨x,hx⟩ : (d.heightFiltration X).space m))).mp
  apply e.equiv.injective
  rw [map_smul,map_smul]
  apply Indexed.ext
  intro i
  funext y
  exact (e.action m x hx g i y).trans (d.mem_cartanWeight.mp hw i g hg y)

end AffineGroup.Flag.Data.HeightIso
end CharTwo
