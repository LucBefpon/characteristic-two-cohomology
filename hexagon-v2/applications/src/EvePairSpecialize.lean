import EvePairUniversal

/-!
# Specialization of the one identity

Use naturality of the affine pairing to specialize the universal equation
along a pair with values in an arbitrary algebra. The second result
identifies the fibre relation using only the fibre at the identity.
-/
namespace EvePair
open CharTwo CharTwo.OrbitOpen QuotAtlas TargetBridge TargetBridge.LRS
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A S T Y D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {G : AffineGroup K A} {b : Binary P (Spec K A) M} {a : Hom M P}
    {F : Hom (Spec K A) P}

theorem evaluate_extend (F : Hom (Spec K A) P) (x : G.Point S) (u : S →ₐ[K] T) :
    (F.comp (Spec.map x.eval)).comp (Spec.map u) =
      F.comp (Spec.map (AffineGroup.Point.extend u x).eval) :=
  congrArg (Hom.comp F) ((Spec.chart K A).map_comp x.eval u)

theorem specialize_pair
    (e : a.comp (b.pair (F.comp (Spec.map (representative G).eval)) (Spec.map (actor G).eval)) =
      F.comp (Spec.map ((actor G)⁻¹ * representative G).eval)) (x g : G.Point S) :
    a.comp (b.pair (F.comp (Spec.map x.eval)) (Spec.map g.eval)) =
      F.comp (Spec.map (g⁻¹ * x).eval) := by
  let u := Algebra.TensorProduct.productMap x.eval g.eval
  have hx : AffineGroup.Point.extend u (representative G) = x :=
    AffineGroup.Point.ext (AlgHom.ext (AffineGroup.product_left _ _))
  have hg : AffineGroup.Point.extend u (actor G) = g :=
    AffineGroup.Point.ext (AlgHom.ext (AffineGroup.product_right _ _))
  have left := evaluate_extend F (representative G) u
  rw [hx] at left
  have right : (Spec.map (actor G).eval).comp (Spec.map u) = Spec.map g.eval :=
    ((Spec.chart K A).map_comp _ u).trans (congrArg Spec.map (congrArg AffineGroup.Point.eval hg))
  have e' := congrArg (fun t => Hom.comp t (Spec.map u)) e
  change a.comp ((b.pair (F.comp (Spec.map (representative G).eval))
    (Spec.map (actor G).eval)).comp (Spec.map u)) =
      (F.comp (Spec.map ((actor G)⁻¹ * representative G).eval)).comp (Spec.map u) at e'
  rwa [b.natural,left,right,evaluate_extend,map_mul,map_inv,hx,hg] at e'

/-- A single identity forces the entire relation to be determined by
the fibre over F(1). No group law for the receiving action is used here. -/
theorem fibre_at_one
    (e : a.comp (b.pair (F.comp (Spec.map (representative G).eval)) (Spec.map (actor G).eval)) =
      F.comp (Spec.map ((actor G)⁻¹ * representative G).eval)) (x y : G.Point S) :
    F.comp (Spec.map x.eval) = F.comp (Spec.map y.eval) ↔
      F.comp (Spec.map (1 : G.Point S).eval) = F.comp (Spec.map (x⁻¹ * y).eval) := by
  have move (p q g : G.Point S) (h : F.comp (Spec.map p.eval) = F.comp (Spec.map q.eval)) :
      F.comp (Spec.map (g⁻¹ * p).eval) = F.comp (Spec.map (g⁻¹ * q).eval) := by
    rw [←specialize_pair e,←specialize_pair e,h]
  constructor
  · intro h
    simpa only [inv_mul_cancel] using move x y x h
  intro h
  simpa only [inv_inv,mul_one,mul_inv_cancel_left] using move 1 (x⁻¹ * y) x⁻¹ h

/-- Scheme-theoretic constancy at the identity on the whole subgroup
can be checked on its quotient algebra, even for nonreduced subgroups. -/
theorem subgroup_test (J : G.SubgroupEquations) (F : Hom (Spec K A) P) :
    F.comp (Spec.map (1 : G.Point J.Coord).eval) = F.comp (Spec.map J.π) ↔
      ∀ {S : Type} [CommRing S] [Algebra K S] (x : G.Point S), x ∈ J.points S →
        F.comp (Spec.map (1 : G.Point S).eval) = F.comp (Spec.map x.eval) := by
  constructor
  · intro e S _ _ x hx
    let u := Ideal.Quotient.liftₐ J.ideal x.eval (fun _ h => (J.test _ x).mp hx h)
    have h := congrArg (fun k => Hom.comp k (Spec.map u)) e
    have d : AffineGroup.Point.extend u (⟨J.π⟩ : G.Point J.Coord) = x := rfl
    exact ((evaluate_extend F (1 : G.Point J.Coord) u).trans
      (by rw [map_one])).symm.trans (h.trans ((evaluate_extend F (⟨J.π⟩ : G.Point J.Coord) u).trans
        (congrArg (fun y => F.comp (Spec.map (AffineGroup.Point.eval y))) d)))
  exact fun h => h _ J.universal

#print axioms evaluate_extend
#print axioms specialize_pair
#print axioms fibre_at_one
#print axioms subgroup_test

end
end EvePair
