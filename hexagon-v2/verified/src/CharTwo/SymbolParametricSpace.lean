import CharTwo.SymbolTangentGenerate

/-!
# Ordered products of parametrized subsets

Record linear spaces of velocities realized in finite type subsets.
Multiplication realizes sums of these spaces in the prescribed order.
Once they span the tangent space, the ordered product meets each of
its translates.
-/
namespace CharTwo.AffineGroup
open scoped Pointwise
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {S T : Set (G.Point K)} {B : Subgroup (G.Point K)} {v w : G.lie}
    {U V : Submodule K G.lie}

theorem Along.mul (h : Along S v) (k : Along T w) : Along (S*T) (v+w) := by
  obtain ⟨_,hf,hs⟩ := h
  obtain ⟨_,hg,ht⟩ := k
  exact ⟨_,hf.mul hg,fun t => ⟨_,hs t,_,ht t,rfl⟩⟩

def velocities (B : Subgroup (G.Point K)) : Submodule K G.lie where
  carrier := {v | ParametricVelocity B v}
  zero_mem' := ⟨_,Parametrized.one G,Set.singleton_subset_iff.mpr B.one_mem,
    fun c => by rw [smul_zero];exact Along.zero (Set.mem_singleton _)⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,hm,hv⟩ ⟨t,ht,hn,hw⟩
    refine ⟨s*t,hs.mul ht,?_,fun c => by rw [smul_add];exact (hv c).mul (hw c)⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact B.mul_mem (hm hx) (hn hy)
  smul_mem' := by
    rintro c _ ⟨s,hs,hm,hv⟩
    exact ⟨s,hs,hm,fun t => by rw [smul_smul];exact hv _⟩

def ParametricSpace (S : Set (G.Point K)) (U : Submodule K G.lie) : Prop :=
  ∃ s, Parametrized s ∧ s ⊆ S ∧ ∀ v ∈ U, Along s v

namespace ParametricSpace

theorem mul (h : ParametricSpace S U) (k : ParametricSpace T V) :
    ParametricSpace (S*T) (U ⊔ V) := by
  obtain ⟨s,hs,hm,hv⟩ := h
  obtain ⟨t,ht,hn,hw⟩ := k
  refine ⟨s*t,hs.mul ht,?_,fun v h => ?_⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hm hx,y,hn hy,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  exact (hv _ hx).mul (hw _ hy)

variable [CharP K 2] [Algebra.FiniteType K A]

theorem subgroup (B : Subgroup (G.Point K)) : ParametricSpace (B : Set (G.Point K)) (velocities B) := by
  let := G.finite_lie
  let b := Module.finBasis K (velocities B)
  obtain ⟨s,hs,hm,hv⟩ := ParametricVelocity.sum (B := B) (v := fun i => (b i).val) Finset.univ
    (fun i _ => (b i).property)
  refine ⟨_,hs,hm,fun v h => ?_⟩
  have he := congrArg (velocities B).subtype (b.sum_repr ⟨v,h⟩)
  rw [map_sum] at he
  simp only [map_smul,Submodule.subtype_apply] at he
  rw [← he]
  exact hv _

theorem translate [IsAlgClosed K] [IsDomain A] (h : ParametricSpace S U) (hu : ∀ v, v ∈ U)
    (g : G.Point K) : ∃ x ∈ S, ∃ y ∈ S, x = g*y := by
  obtain ⟨s,hs,hm,hv⟩ := h
  have hd : G.AllDirections s := fun v => hv _ (hu v)
  obtain ⟨C,rC,aC,fC,z,hz⟩ := hs
  have hi : Function.Injective z.eval := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    apply hd.dense
    intro x hx
    obtain ⟨f,rfl⟩ := (hz x).mp hx
    rw [Point.extend_eval,ha,map_zero]
  obtain ⟨p,q,he⟩ := Vertex.common_translate hi g
  exact ⟨_,hm ((hz _).mpr ⟨p,rfl⟩),_,hm ((hz _).mpr ⟨q,rfl⟩),he⟩

end ParametricSpace
end
end CharTwo.AffineGroup
