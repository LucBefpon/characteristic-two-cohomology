import CharTwo.DegreeFinite
import CharTwo.VertexInducedAction
import CharTwo.Height

/-!
# The action on the ring of the covering orbit

Left translation restricts to right invariants. At evaluation at the
identity the orbit pullback is precisely the inclusion in the regular
functions on the group. This construction uses the entire group scheme.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} (Y : G.AlgebraAction B) (y : B →ₐ[K] K)

def coverPoint : Y.reducedRight y →ₐ[K] K := G.ε.comp (Y.reducedRight y).val

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)

include s in
theorem coverAction_exists :
    ∃ X : G.AlgebraAction (Y.reducedRight y), X.Equivariant G.leftRegular (Y.reducedRight y).val := by
  have hd := G.separating_of_smooth s
  have hs : Symbol.Weights.Stable G.leftRegular.rep.onPoints (Y.reducedRight y).toSubmodule := by
    rw [G.leftRegular_points,Y.reducedRight_eq y hd]
    intro g a ha j hj
    have e : G.regularR j a = a := ha j hj
    exact (G.commutesLR g j a).symm.trans (congrArg (G.regularL g) e)
  apply exists_of_injective G.leftRegular _ Subtype.val_injective
  intro u a
  exact ⟨⟨_,Representation.stable_of_points hd _ _ hs a.property u⟩,rfl⟩

def coverAction : G.AlgebraAction (Y.reducedRight y) :=
  (Y.coverAction_exists y s).choose

theorem cover_inclusion :
    (Y.coverAction y s).Equivariant G.leftRegular (Y.reducedRight y).val :=
  (Y.coverAction_exists y s).choose_spec

theorem cover_orbit :
    (Y.coverAction y s).orbitAt (Y.coverPoint y) = (Y.reducedRight y).val := by
  have e := Y.cover_inclusion y s (1 : G.Point A).eval G.generic⁻¹
  rw [G.leftRegular_point,inv_inv,mul_one] at e
  exact e.symm

theorem cover_dense (a : Y.reducedRight y)
    (ha : ∀ g : G.Point K,
      g.eval ((Y.coverAction y s).orbitAt (Y.coverPoint y) a) = 0) : a = 0 := by
  rw [Y.cover_orbit y s] at ha
  apply Subtype.ext
  exact G.separating_of_smooth s (fun g => (ha g).trans (map_zero g.eval).symm)

namespace OrbitRow
variable {Y y} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : Y.OrbitRow y f F D)

theorem upper_equivariant :
    Y.Equivariant (Y.coverAction y s) h.upper := by
  apply equivariant_iff.mpr
  refine (Representation.intertwines_points (G.separating_of_smooth s) Y.rep
    (Y.coverAction y s).rep h.upper.toLinearMap).mpr ?_
  intro g b
  rw [act_rep,act_rep,AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply]
  apply Subtype.ext
  rw [h.upper_val,← show G.leftRegular.act g (h.upper b).val =
    ((Y.coverAction y s).act g (h.upper b)).val from Equivariant.on_act (Y.cover_inclusion y s) g (h.upper b)]
  rw [h.upper_val,Y.orbitAt_act,← act_rep,G.leftRegular_points]

end OrbitRow

end
end CharTwo.AffineGroup.AlgebraAction
