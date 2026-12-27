import CharTwo.VertexOrbitOpenFunctions

/-!
# The invariant ring is the ring of all regular functions upstairs

The equivalence for G/J is an algebra equivalence with the actual
subalgebra of K[G]. In the open embedding into Spec R, the inverse
is exactly restriction of functions on Spec R to the open.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup
variable {G : AffineGroup K A} {J : G.SubgroupEquations} {P : Target K}
    {n : Morphism (groupFunctor G) P} (X : G.AlgebraAction B) (y : B →ₐ[K] K)

theorem reduced_range (h : Homogeneous J n) (e : J.ideal = Hull.ideal (X.stabilizer y)) :
    (pullGlobal n).range = X.reducedRight y := by
  apply Subalgebra.ext
  intro a
  rw [global_range h]
  change _ ↔ (Hull.incl (X.stabilizer y)).RightFixed a
  constructor
  · intro ha S _ _ g j
    have hj : (Hull.incl (X.stabilizer y)).point j ∈ (J.incl.point (R := S)).range := by
      rw [J.range,J.test,e]
      exact (Hull.points _ _).mp ⟨j,rfl⟩
    obtain ⟨x,hx⟩ := hj
    rw [←hx]
    exact ha S g x
  intro ha S _ _ g j
  have hj : J.incl.point j ∈ ((Hull.incl (X.stabilizer y)).point (R := S)).range := by
    rw [Hull.points]
    have hj' := (J.test S (J.incl.point j)).mp (by rw [←J.range];exact ⟨j,rfl⟩)
    exact le_trans (le_of_eq e.symm) hj'
  obtain ⟨x,hx⟩ := hj
  rw [←hx]
  exact ha S g x

def reducedGlobal (h : Homogeneous J n) (e : J.ideal = Hull.ideal (X.stabilizer y)) :
    global P ≃ₐ[K] X.reducedRight y :=
  (AlgEquiv.ofInjective (pullGlobal n) (global_injective h.cover)).trans
    (Subalgebra.equivOfEq _ _ (reduced_range X y h e))

theorem reducedGlobal_apply (h : Homogeneous J n) (e : J.ideal = Hull.ideal (X.stabilizer y))
    (p : global P) : (reducedGlobal X y h e p).val = pullGlobal n p := rfl

def restrictGlobal (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B]
    (U : Set B) : B →ₐ[K] global (represented K U) where
  toFun b := ⟨fun _ p => p.val b,fun _ _ => rfl⟩
  map_zero' := Subtype.ext (funext fun _ => funext fun p => map_zero p.val)
  map_one' := Subtype.ext (funext fun _ => funext fun p => map_one p.val)
  map_mul' x y := Subtype.ext (funext fun _ => funext fun p => map_mul p.val x y)
  map_add' x y := Subtype.ext (funext fun _ => funext fun p => map_add p.val x y)
  commutes' k := Subtype.ext (funext fun _ => funext fun p => p.val.commutes k)

theorem restriction_value {U : Set B} (b : B) (p : Test K U S) :
    atPoint (P := represented K U) (restrictGlobal K U b).val p = p.val b := rfl

theorem restricted_inverse {U : Set ↥(X.reducedRight y)}
    {m : Morphism (groupFunctor G) (represented K U)}
    (h : Homogeneous J m) (e : J.ideal = Hull.ideal (X.stabilizer y))
    (hi : (m.app G.generic).val = (X.reducedRight y).val) :
    (reducedGlobal X y h e).symm.toAlgHom = restrictGlobal K U := by
  apply AlgHom.ext
  intro b
  apply (reducedGlobal X y h e).injective
  rw [AlgEquiv.toAlgHom_apply,AlgEquiv.apply_symm_apply]
  exact Subtype.ext (DFunLike.congr_fun hi.symm b)

end
end CharTwo.OrbitOpen
