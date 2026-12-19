import CharTwo.TheoremA
import CharTwo.BarFrobenius
import CharTwo.VertexGorensteinEquiv

/-!
# Rational conjugation on the derived endomorphism algebra

Cohomology in the main proof uses the normalized bar complex. Here the
same action is read on endomorphisms of the injective resolution modulo
homotopy. The coaction is characterized on all test algebras by the
conjugated normalized cochains. On field points it is the derived
restriction under the actual conjugation morphism.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup Symbol Frontier.Tate

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {J : AffineGroup K B}


theorem RingConclusion.transfer (h : RingConclusion K B) (e : B ≃ₐ[K] C) :
    RingConclusion K C := by
  let := h.domain
  let := h.normal
  exact ⟨h.finite.equiv e, Function.Injective.isDomain e.symm e.symm.injective,
    IsIntegrallyClosed.of_equiv e.toRingEquiv,
    Vertex.gorenstein_equiv e.symm.toRingEquiv h.gorenstein⟩

namespace AffineGroup

theorem AlgebraAction.Equivariant.reverse {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {e : B ≃ₐ[K] C} (h : X.Equivariant Y e.toAlgHom) : Y.Equivariant X e.symm.toAlgHom := by
  apply equivariant_action.mpr
  intro u x
  obtain ⟨b,rfl⟩ := e.surjective x
  change X.rep.action u (e.symm (e b)) = e.symm (Y.rep.action u (e b))
  rw [AlgEquiv.symm_apply_apply]
  exact (congrArg e.symm (h.on_rep u b)).trans (e.symm_apply_apply _)
    |>.symm

variable [CharP K 2] [Algebra.FiniteType K A] (G)

instance extCommRing : CommRing G.FirstExt where
  __ := (inferInstance : Ring G.FirstExt)
  mul_comm x y := G.barExt.symm.injective (by
    rw [map_mul,map_mul]; exact _root_.mul_comm _ _)

theorem barExt_mem_iff (q : ℕ) (x : G.H) : G.barExt x ∈ G.FirstExtq q ↔ x ∈ G.Hq q := by
  rw [← G.barExt_degree]
  exact ⟨fun ⟨y,hy,he⟩ => G.barExt.injective he ▸ hy,fun h => ⟨x,h,rfl⟩⟩

theorem extAction_exists : ∃ X : G.AlgebraAction G.FirstExt,
    X.Equivariant G.cupAction G.barExt.symm.toAlgHom :=
  AlgebraAction.exists_of_injective _ _ G.barExt.symm.injective
    (fun _ _ => G.barExt.symm.surjective _)

def extAction : G.AlgebraAction G.FirstExt := G.extAction_exists.choose

theorem ext_to_bar : G.extAction.Equivariant G.cupAction G.barExt.symm.toAlgHom :=
  G.extAction_exists.choose_spec

theorem bar_to_ext : G.cupAction.Equivariant G.extAction G.barExt.toAlgHom :=
  AlgebraAction.Equivariant.reverse (e := G.barExt.symm) G.ext_to_bar

theorem ext_action (u : G.Dual) (x : G.H) :
    G.extAction.rep.action u (G.barExt x) = G.barExt (G.cupAction.rep.action u x) :=
  AlgebraAction.Equivariant.on_rep G.bar_to_ext u x

theorem ext_action_test {ι R : Type} [Fintype ι] (b : Module.Basis ι K G.Aug)
    [CommRing R] [Algebra K R] (g : G.Point R) (u : R →ₗ[K] K)
    (z : Bar.cycles K G.Aug) :
    G.extAction.rep.action (Dual.ofLin G (u.comp g.eval.toLinearMap))
      (G.barExt (Bar.cls K G.Aug z)) = G.barExt (Bar.cls K G.Aug (G.barTestCycle b g u z)) := by
  rw [ext_action,G.cup_action_bar_test b]

theorem ext_action_field (g : G.Point K) : G.extAction.act g = (conjugate g).pullExt := by
  apply AlgHom.ext
  intro x
  obtain ⟨y,rfl⟩ := G.barExt.surjective x
  change G.extAction.act g (G.barExt.toAlgHom y) = _
  rw [AlgebraAction.Equivariant.on_act G.bar_to_ext,G.cup_act,Hom.pullExt_barExt]
  rfl

theorem extAction_frobenius (s : G.Smooth) :
    ∃! X : G.frobeniusTwist.AlgebraAction G.FirstExt,
      G.extAction.Over X G.relativeFrobenius (AlgHom.id K G.FirstExt) := by
  apply (G.extAction.frobenius_factor_iff s).mp
  apply (Representation.factors_iff_lie _ s).mpr
  intro x v
  obtain ⟨b,rfl⟩ := G.barExt.surjective x
  change G.extAction.rep.action v.val (G.barExt b) = 0
  rw [G.ext_action,show G.cupAction.rep.action v.val b = 0 from G.cup_deriv_zero v b,map_zero]

end AffineGroup
end
end CharTwo
