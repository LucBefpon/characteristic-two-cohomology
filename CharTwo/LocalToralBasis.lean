import CharTwo.LocalToralSquare

/-!
# Coroot bases and toral tangent coordinates

An integral basis of cocharacters gives an actual basis of the toral
Lie algebra after differentiation. The proof uses the dual integral
characters and allows arbitrary characteristic of the base field.
-/

namespace CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {r : ℕ} {I : Type} [Fintype I] (B : Module.Basis I ℤ (Lattice r))

def dualChar (i : I) : Lattice r := fun j => B.repr (Pi.basisFun ℤ (Fin r) j) i

omit [Fintype I] in
theorem dualChar_pair (i : I) (y : Lattice r) : pair (dualChar B i) y = B.repr y i := by
  have h := congrArg (B.coord i) ((Pi.basisFun ℤ (Fin r)).sum_repr y)
  simpa only [pair,dualChar,map_sum,map_smul,Module.Basis.coord_apply,Pi.basisFun_repr,
    smul_eq_mul,mul_comm] using h

omit [Fintype I] in
theorem dualChar_self (i : I) : pair (dualChar B i) (B i) = 1 := by
  rw [dualChar_pair,Module.Basis.repr_self,Finsupp.single_eq_same]

def onCochar (a : Lattice r) : Lattice r →+ ℤ where
  toFun := pair a
  map_add' := pair_add a
  map_zero' := pair_zero a

theorem dualChar_sum (a : Lattice r) : ∑ i, pair a (B i) • dualChar B i = a := by
  funext j
  have he : onCochar a (Pi.basisFun ℤ (Fin r) j) = a j := by
    change pair a _ = _
    rw [Pi.basisFun_apply,pair,Finset.sum_eq_single j]
    · rw [Pi.single_eq_same,mul_one]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk,mul_zero]
    exact fun hn => (hn (Finset.mem_univ j)).elim
  rw [← he,← B.sum_repr (Pi.basisFun ℤ (Fin r) j),map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id,mul_comm]
  rfl

end
end CharTwo.Lattice

namespace CharTwo.AffineGroup.Torus
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {I : Type} [Fintype I] {T : G.Torus r} {x : G.lie}

def differentialAt (T : G.Torus r) (x : G.lie) (hx : x ∈ subgroupLie T.τ.range) :
    Lattice r →+ K where
  toFun := fun a => T.dChar a x
  map_zero' := T.dChar_zero hx
  map_add' := T.dChar_add hx

structure ToralFrame (T : G.Torus r) (B : Module.Basis I ℤ (Lattice r)) (H : I → G.lie) : Prop where
  toral : ∀ i, H i ∈ subgroupLie T.τ.range
  pairing : ∀ i a, T.dChar a (H i) = (Lattice.pair a (B i) : K)

namespace ToralFrame
variable {B : Module.Basis I ℤ (Lattice r)} {H : I → G.lie} (h : T.ToralFrame B H)
include h

omit [Fintype I] in
theorem dual (i j : I) [Decidable (i = j)] :
    T.dChar (dualChar B j) (H i) = if i = j then 1 else 0 := by
  rw [h.pairing,dualChar_pair,Module.Basis.repr_self_apply]
  split <;> simp

theorem coordinate (c : I → K) (j : I) :
    T.dChar (dualChar B j) (∑ i, c i • H i) = c j := by
  classical
  rw [map_sum,Finset.sum_eq_single j]
  · rw [map_smul,h.dual,ite_eq_left rfl,smul_eq_mul,mul_one]
  · intro i _ hi
    rw [map_smul,h.dual,ite_eq_right hi,smul_zero]
  exact fun hn => (hn (Finset.mem_univ j)).elim

theorem sum (hx : x ∈ subgroupLie T.τ.range) :
    ∑ i, T.dChar (dualChar B i) x • H i = x := by
  apply sub_eq_zero.mp
  apply T.dChar_detect ((subgroupLie _).sub_mem (Submodule.sum_mem _
    fun i _ => Submodule.smul_mem _ _ (h.toral i)) hx)
  intro a
  rw [map_sub,map_sum,sub_eq_zero]
  have he := congrArg (T.differentialAt x hx) (dualChar_sum B a)
  rw [map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) he
  rw [map_smul,h.pairing,map_zsmul,zsmul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem integral_sum (hx : x ∈ subgroupLie T.τ.range) {y : Lattice r}
    (he : ∀ a, T.dChar a x = (Lattice.pair a y : K)) :
    ∑ i, (B.repr y i : K) • H i = x := by
  simpa only [he,dualChar_pair] using h.sum hx

omit [Fintype I] in
theorem ne (i : I) : H i ≠ 0 := by
  intro he
  have hh := h.pairing i (dualChar B i)
  rw [dualChar_self,Int.cast_one,he,map_zero] at hh
  exact zero_ne_one hh

theorem indep : LinearIndependent K H := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  rw [← h.coordinate c j,hc,map_zero]

theorem span : Submodule.span K (Set.range H) = subgroupLie T.τ.range := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ h.toral i
  intro v hv
  rw [← h.sum hv]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

end ToralFrame
end
end CharTwo.AffineGroup.Torus
