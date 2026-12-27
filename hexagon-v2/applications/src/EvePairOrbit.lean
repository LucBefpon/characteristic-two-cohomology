import EvePairCriterion
import EvePairSpecialize

/-!
# Orbit form when the receiving multiplication law is available

The rule in the comparison files is a right action on test points.
Thus the orbit equation uses the inverse of the tautological point.
Only the reverse implication needs a multiplication law on the receiver,
and only over the tensor algebra.
-/
namespace EvePair
open CharTwo CharTwo.OrbitOpen QuotAtlas TargetBridge TargetBridge.LRS
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R A S Y D : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] [CommRing S] [Algebra K S]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {hc : Covers j (charts j)} {J : G.SubgroupEquations}
    {b : Binary P (Spec K A) M} {a : Hom M P} {F : Hom (Spec K A) P}

abbrev actOn (b : Binary P (Spec K A) M) (a : Hom M P)
    (p : Hom (Spec K S) P) (g : G.Point S) : Hom (Spec K S) P :=
  a.comp (b.pair p (Spec.map g.eval))

theorem orbit_of_pair
    (e : actOn b a (F.comp (Spec.map (representative G).eval)) (actor G) =
      F.comp (Spec.map ((actor G)⁻¹ * representative G).eval)) :
    actOn b a (F.comp (Spec.map (1 : G.Point A).eval)) G.generic⁻¹ = F := by
  have h := specialize_pair e 1 G.generic⁻¹
  have g : Spec.map G.generic.eval = Hom.ident (Spec K A) := by
    apply (Spec.chart K A).hom_ext (fun _ => trivial) (fun _ => trivial)
    exact fun p r => Spec.map_coord G.generic.eval p r
  rw [inv_inv,mul_one,g] at h
  exact h

theorem specialize_orbit
    (e : actOn b a (F.comp (Spec.map (1 : G.Point A).eval)) G.generic⁻¹ = F)
    (x : G.Point S) :
    actOn b a (F.comp (Spec.map (1 : G.Point S).eval)) x⁻¹ = F.comp (Spec.map x.eval) := by
  have r : (Spec.map (G.generic⁻¹).eval).comp (Spec.map x.eval) = Spec.map (x⁻¹).eval := by
    have d := map_inv (AffineGroup.Point.extend x.eval) G.generic
    rw [G.extend_generic] at d
    exact ((Spec.chart K A).map_comp _ _).trans
      (congrArg Spec.map (congrArg AffineGroup.Point.eval d))
  have h := congrArg (fun f => Hom.comp f (Spec.map x.eval)) e
  change a.comp ((b.pair (F.comp (Spec.map (1 : G.Point A).eval))
    (Spec.map (G.generic⁻¹).eval)).comp (Spec.map x.eval)) = _ at h
  rw [b.natural,evaluate_extend,map_one,r] at h
  exact h

/-- The orbit through the marked point suffices for a true action. -/
theorem equivariant_iff_orbit (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j)
    (b : Binary P (Spec K A) M) (a : Hom M P) (i : Hom (openSpec K (zariski (charts j))) P)
    (mul : ∀ (p : Hom (Spec K (A ⊗[K] A)) P) (u v : G.Point (A ⊗[K] A)),
      actOn b a (actOn b a p u) v = actOn b a p (u * v)) :
    Equivariant X b a i ↔
      let F := i.comp (asMap (⟨j,hc⟩ : Test K (charts j) A))
      actOn b a (F.comp (Spec.map (1 : G.Point A).eval)) G.generic⁻¹ = F := by
  refine (equivariant_iff_pair m hj b a i).trans ⟨fun e => orbit_of_pair e,fun e => ?_⟩
  let F := i.comp (asMap (⟨j,hc⟩ : Test K (charts j) A))
  change actOn b a (F.comp (Spec.map (representative G).eval)) (actor G) =
    F.comp (Spec.map ((actor G)⁻¹ * representative G).eval)
  rw [←specialize_orbit e (representative G),←specialize_orbit e ((actor G)⁻¹ * representative G),
    mul,mul_inv_rev,inv_inv]

#print axioms orbit_of_pair
#print axioms specialize_orbit
#print axioms equivariant_iff_orbit

end
end EvePair
