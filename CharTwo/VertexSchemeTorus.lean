import CharTwo.VertexSchemeCharacter

/-!
# The coordinate algebra of the chosen torus

The Laurent-regular closed chart in the theorem data identifies the
reduced subgroup scheme with the split torus. In particular the
integral character lattice used in the statement is the actual one.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)

def chartPoint (t : TorusPoints K r) : (Hull.scheme T.τ.range).Point K :=
  Hull.member T.τ.range (show T.τ t ∈ T.τ.range from ⟨t,rfl⟩)

theorem chartPoint_eval (t : TorusPoints K r) (a : Lattice r) :
    (T.chartPoint t).eval (T.characterCoord a) = (character a t : K) :=
  T.characterCoord_eval a t

theorem coord_ext {x y : Hull.Coord T.τ.range}
    (h : ∀ t, (T.chartPoint t).eval x = (T.chartPoint t).eval y) : x = y := by
  apply Hull.separating T.τ.range
  intro g
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := Hull.member_onto T.τ.range T.closed g
  exact h t

theorem characterCoord_zero : T.characterCoord 0 = 1 := by
  apply T.coord_ext
  intro t
  rw [T.chartPoint_eval,character_zero,Units.val_one,map_one]

theorem characterCoord_add (a b : Lattice r) :
    T.characterCoord (a+b) = T.characterCoord a * T.characterCoord b := by
  apply T.coord_ext
  intro t
  rw [map_mul,T.chartPoint_eval,T.chartPoint_eval,T.chartPoint_eval,character_add,Units.val_mul]

def characterHom : Multiplicative (Lattice r) →* Hull.Coord T.τ.range where
  toFun x := T.characterCoord (Multiplicative.toAdd x)
  map_one' := T.characterCoord_zero
  map_mul' _ _ := T.characterCoord_add _ _

def laurentMap : AddMonoidAlgebra K (Lattice r) →ₐ[K] Hull.Coord T.τ.range :=
  AddMonoidAlgebra.lift K _ _ T.characterHom

theorem laurentMap_single (a : Lattice r) (b : K) :
    T.laurentMap (AddMonoidAlgebra.single a b) = b • T.characterCoord a :=
  AddMonoidAlgebra.lift_single T.characterHom a b

theorem laurentMap_eval (t : TorusPoints K r) (x : AddMonoidAlgebra K (Lattice r)) :
    (T.chartPoint t).eval (T.laurentMap x) =
      ∑ a ∈ x.coeff.support, (character a t : K) • x.coeff a := by
  rw [laurentMap,AddMonoidAlgebra.lift_apply,Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (T.chartPoint t).eval (x.coeff a • T.characterCoord a) = _
  rw [map_smul,T.chartPoint_eval,smul_eq_mul,smul_eq_mul,mul_comm]

theorem laurentMap_surjective : Function.Surjective T.laurentMap := by
  intro z
  obtain ⟨c,rfl⟩ := Hull.onto T.τ.range z
  obtain ⟨s,b,h⟩ := T.regular c
  refine ⟨∑ a ∈ s, AddMonoidAlgebra.single a (b a),T.coord_ext fun t => ?_⟩
  rw [map_sum,map_sum]
  change _ = (T.τ t).eval c
  rw [h]
  exact Finset.sum_congr rfl fun a _ => by
    rw [T.laurentMap_single,map_smul,T.chartPoint_eval,smul_eq_mul]

theorem laurentMap_injective [Infinite K] : Function.Injective T.laurentMap := by
  intro x y e
  apply sub_eq_zero.mp
  have he : T.laurentMap (x-y) = 0 := by rw [map_sub,e,sub_self]
  generalize x-y = z at *
  have h (t : TorusPoints K r) :
      ∑ a ∈ z.coeff.support, (character a t : K) • z.coeff a =
        ∑ a ∈ z.coeff.support, (character a t : K) • (0 : K) := by
    rw [←T.laurentMap_eval,he,map_zero]
    simp
  apply AddMonoidAlgebra.ext
  rw [AddMonoidAlgebra.coeff_zero]
  apply Finsupp.ext
  intro a
  by_cases ha : a ∈ z.coeff.support
  · exact coefficient_eq z.coeff.support z.coeff (fun _ => 0) h a ha
  exact Finsupp.notMem_support_iff.mp ha

def laurentEquiv [Infinite K] : AddMonoidAlgebra K (Lattice r) ≃ₐ[K] Hull.Coord T.τ.range :=
  AlgEquiv.ofBijective T.laurentMap ⟨T.laurentMap_injective,T.laurentMap_surjective⟩

theorem laurentEquiv_monomial [Infinite K] (a : Lattice r) :
    T.laurentEquiv (AddMonoidAlgebra.single a 1) = T.characterCoord a :=
  (T.laurentMap_single a 1).trans (one_smul K _)

end
end CharTwo.AffineGroup.Torus
