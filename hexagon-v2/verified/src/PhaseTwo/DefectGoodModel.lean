import AstraSprint.TheoremD
import CharTwo.VertexHaarReverse

/-!
# Normal models defined by infinitesimal stabilizers

In the functions on G impose right invariance under the ordinary stabilizer
and vanishing under the right vector fields of the scheme-theoretic
stabilizer. Cancellation proves normality. The orbit differential of the
new algebra has exactly the same kernel as the ordinary one.
-/

namespace PhaseTwo.DefectGood
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A}

def stationary (J : Subgroup (G.Point K)) (C : Submodule K G.lie) : Subalgebra K A where
  carrier := { a | a ∈ G.rightInvariants J ∧ ∀ v ∈ C, Cartier.field G v a = 0 }
  zero_mem' := ⟨(G.rightInvariants J).zero_mem,fun _ _ => map_zero _⟩
  one_mem' := ⟨(G.rightInvariants J).one_mem,
    fun v _ => (G.rightRegular.deriv v).map_one_eq_zero⟩
  algebraMap_mem' c := ⟨(G.rightInvariants J).algebraMap_mem c,
    fun v _ => (G.rightRegular.deriv v).map_algebraMap c⟩
  add_mem' ha hb := ⟨(G.rightInvariants J).add_mem ha.1 hb.1,
    fun v hv => by rw [map_add,ha.2 v hv,hb.2 v hv,add_zero]⟩
  mul_mem' ha hb := ⟨(G.rightInvariants J).mul_mem ha.1 hb.1,
    fun v hv => by rw [Cartier.field_product,ha.2 v hv,hb.2 v hv,mul_zero,mul_zero,add_zero]⟩

theorem stationary_normal [IsDomain A] [IsIntegrallyClosed A]
    (J : Subgroup (G.Point K)) (C : Submodule K G.lie) :
    IsIntegrallyClosed (stationary J C) := by
  apply normal_of_cancel (stationary J C).val Subtype.val_injective
  intro a b hb ha
  obtain ⟨z,hz⟩ := ha
  change z.val = a * b.val at hz
  have hb' : b.val ≠ 0 := fun he => hb (Subtype.ext he)
  refine ⟨⟨a,?_,?_⟩,rfl⟩
  · intro g hg
    have he := z.property.1 g hg
    rw [hz,map_mul,b.property.1 g hg] at he
    exact mul_right_cancel₀ hb' he
  · intro v hv
    have he := z.property.2 v hv
    rw [hz,Cartier.field_product,b.property.2 v hv,mul_zero,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left hb'

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]

theorem stationary_action_exists (s : G.Smooth) (J : Subgroup (G.Point K))
    (C : Submodule K G.lie) :
    ∃ Z : G.AlgebraAction (stationary J C),
      Z.Equivariant G.leftRegular (stationary J C).val := by
  have sep := G.separating_of_smooth s
  have hs : Symbol.Weights.Stable G.leftRegular.rep.onPoints (stationary J C).toSubmodule := by
    rw [G.leftRegular_points]
    intro g a ha
    refine ⟨?_,fun v hv => ?_⟩
    · intro j hj
      have e : G.regularR j a = a := ha.1 j hj
      exact (G.commutesLR g j a).symm.trans (congrArg (G.regularL g) e)
    · rw [Cartier.commute sep,ha.2 v hv,map_zero]
  apply exists_of_injective G.leftRegular _ Subtype.val_injective
  intro u a
  exact ⟨⟨_,Representation.stable_of_points sep _ _ hs a.property u⟩,rfl⟩

def stationaryAction (s : G.Smooth) (J : Subgroup (G.Point K))
    (C : Submodule K G.lie) : G.AlgebraAction (stationary J C) :=
  (stationary_action_exists s J C).choose

theorem stationary_equivariant (s : G.Smooth) (J : Subgroup (G.Point K))
    (C : Submodule K G.lie) :
    (stationaryAction s J C).Equivariant G.leftRegular (stationary J C).val :=
  (stationary_action_exists s J C).choose_spec

theorem stationary_act (s : G.Smooth) (J : Subgroup (G.Point K))
    (C : Submodule K G.lie) (g : G.Point K) (a : stationary J C) :
    ((stationaryAction s J C).act g a).val = G.regularL g a.val := by
  have he : G.leftRegular.act g a.val = ((stationaryAction s J C).act g a).val :=
    Equivariant.on_act (stationary_equivariant s J C) g a
  rw [← act_rep,G.leftRegular_points] at he
  exact he.symm

theorem stationary_orbit (s : G.Smooth) (J : Subgroup (G.Point K))
    (C : Submodule K G.lie) :
    (stationaryAction s J C).orbitAt (G.ε.comp (stationary J C).val) = (stationary J C).val := by
  have he := stationary_equivariant s J C (1 : G.Point A).eval G.generic⁻¹
  rw [G.leftRegular_point,inv_inv,mul_one] at he
  exact he.symm

variable (X : G.AlgebraAction B) (y : B →ₐ[K] K)

abbrev model := stationary (X.stabilizer y) (X.orbitDifferential y).ker

abbrev modelAction (s : G.Smooth) := stationaryAction s (X.stabilizer y) (X.orbitDifferential y).ker

abbrev modelPoint := G.ε.comp (model X y).val

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem orbit_mem_model (sep : G.separating) (b : B) : X.orbitAt y b ∈ model X y := by
  refine ⟨X.orbitAt_invariant y b,fun v hv => ?_⟩
  apply sep
  intro g
  rw [← G.regular_apply,Cartier.value sep,← X.orbitAt_act,map_zero,
    ← Cartier.tangent_inv,← X.orbitDifferential_inverse,LinearMap.mem_ker.mp hv]
  rfl

def inclusion (s : G.Smooth) : B →ₐ[K] model X y :=
  (X.orbitAt y).codRestrict _ (orbit_mem_model X y (G.separating_of_smooth s))

theorem inclusion_equivariant (s : G.Smooth) :
    X.Equivariant (modelAction X y s) (inclusion X y s) := by
  apply equivariant_iff.mpr
  apply (Representation.intertwines_points (G.separating_of_smooth s) X.rep
    (modelAction X y s).rep (inclusion X y s).toLinearMap).mpr
  intro g b
  rw [act_rep,act_rep,AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply]
  apply Subtype.ext
  rw [stationary_act]
  exact (X.orbitAt_act y g b).symm

theorem model_kernel (s : G.Smooth) :
    ((modelAction X y s).orbitDifferential (modelPoint X y)).ker =
      (X.orbitDifferential y).ker := by
  have sep := G.separating_of_smooth s
  have horb : (modelAction X y s).orbitAt (modelPoint X y) = (model X y).val :=
    stationary_orbit s _ _
  apply le_antisymm
  · intro v hv
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro b
    have he := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) (inclusion X y s b)
    rw [orbitDifferential_inverse,horb] at he
    rw [orbitDifferential_inverse]
    exact he
  intro v hv
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro a
  rw [orbitDifferential_inverse,horb,Cartier.tangent_inv,← Cartier.field_counit sep]
  change G.ε (Cartier.field G v a.val) = 0
  rw [a.property.2 v hv,map_zero]

theorem model_rank (s : G.Smooth) :
    Module.finrank K (LinearMap.range ((modelAction X y s).orbitDifferential (modelPoint X y))) =
      Module.finrank K (LinearMap.range (X.orbitDifferential y)) := by
  let := G.finite_lie
  have ha := ((modelAction X y s).orbitDifferential (modelPoint X y)).finrank_range_add_finrank_ker
  have hb := (X.orbitDifferential y).finrank_range_add_finrank_ker
  rw [model_kernel X y s] at ha
  exact Nat.add_right_cancel (ha.trans hb.symm)

end
end PhaseTwo.DefectGood
