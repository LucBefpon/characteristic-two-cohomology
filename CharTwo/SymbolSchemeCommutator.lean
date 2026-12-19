import CharTwo.SymbolSchemeMaximal

/-!
# Commutators on reduced closures

For any abstract subgroup of rational points, the commutator of the
two generic points of its reduced closure belongs to the closure of
the abstract commutator subgroup. The subgroup itself need not be closed.
-/
namespace CharTwo.AffineGroup.Hull
noncomputable section
set_option autoImplicit false
open scoped TensorProduct commutatorElement
open Algebra.TensorProduct
variable {K A S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} (H : Subgroup (G.Point K))

theorem product_ext_members {s t : Coord H ⊗[K] Coord H} (h : ∀ x y : H,
    productMap (member H x.property).eval (member H y.property).eval s =
    productMap (member H x.property).eval (member H y.property).eval t) : s = t := by
  have left (x y : (scheme H).Point K) (z : Coord H ⊗[K] Coord H) :
      x.eval (Bar.FiniteGroup.slice y.eval.toLinearMap z) = productMap x.eval y.eval z := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul a b =>
      rw [Bar.FiniteGroup.slice_simple,map_smul,smul_eq_mul,productMap_apply_tmul]
      exact mul_comm _ _
  have right (x y : (scheme H).Point K) (z : Coord H ⊗[K] Coord H) :
      y.eval (slice x.eval.toLinearMap z) = productMap x.eval y.eval z := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul a b => rw [slice_tmul,map_smul,smul_eq_mul,productMap_apply_tmul]; rfl
  apply (separating H).tensor
  intro y
  apply equality_of_members
  intro x
  rw [left,left,←right,←right]
  apply congrArg y.eval
  apply equality_of_members
  intro z
  rw [right,right]
  exact h x z

def genericCommutator : G.Point (Coord H ⊗[K] Coord H) :=
  let x : (scheme H).Point (Coord H ⊗[K] Coord H) := ⟨includeLeft⟩
  let y : (scheme H).Point (Coord H ⊗[K] Coord H) := ⟨includeRight⟩
  ⁅(incl H).point x,(incl H).point y⁆

theorem genericCommutator_at (x y : (scheme H).Point S) :
    Point.extend (productMap x.eval y.eval) (genericCommutator H) =
      ⁅(incl H).point x,(incl H).point y⁆ := by
  let i : (scheme H).Point (Coord H ⊗[K] Coord H) := ⟨includeLeft⟩
  let j : (scheme H).Point (Coord H ⊗[K] Coord H) := ⟨includeRight⟩
  let e := productMap x.eval y.eval
  have hi : Point.extend e i = x := Point.ext (AlgHom.ext (product_left _ _))
  have hj : Point.extend e j = y := Point.ext (AlgHom.ext (product_right _ _))
  change Point.extend e ⁅(incl H).point i,(incl H).point j⁆ = _
  rw [map_commutatorElement]
  have hi' : Point.extend e ((incl H).point i) = (incl H).point x := congrArg (incl H).point hi
  have hj' : Point.extend e ((incl H).point j) = (incl H).point y := congrArg (incl H).point hj
  rw [hi',hj']

theorem commutator_range (S : Type) [CommRing S] [Algebra K S] :
    ⁅((incl H).point (R := S)).range,((incl H).point (R := S)).range⁆ ≤
      ((incl ⁅H,H⁆).point (R := S)).range := by
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [←genericCommutator_at,points]
  apply InSubgroup.extend
  intro a ha
  apply product_ext_members
  intro u v
  rw [map_zero]
  change (Point.extend (productMap (member H u.property).eval (member H v.property).eval)
    (genericCommutator H)).eval a = 0
  rw [genericCommutator_at,incl_member,incl_member]
  exact ha _ (Subgroup.commutator_mem_commutator u.property v.property)

end
end CharTwo.AffineGroup.Hull
