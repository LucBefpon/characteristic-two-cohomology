import PhaseTwo.OrbitFieldRational
import PhaseTwo.KernelFieldPair

/-! # Rational representatives of the two geometric orbits suffice independently -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
open LineField HeightConjugate KernelField
open CharTwo.Extension.Splitting CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]

theorem translated (sep : G.separating) (X : G.AlgebraAction B)
    (p : B →ₐ[K] K) (g : G.Point K) :
    ideal X (p.comp (X.act g⁻¹)) = ideal X p := by
  ext b
  change X.orbitAt _ b = 0 ↔ X.orbitAt p b = 0
  rw [translate_pull sep]
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  have he := congrArg (G.rightPull g⁻¹) h
  rw [← AlgHom.comp_apply,← rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply,map_zero]
    at he
  exact he

variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] [IsAlgClosed L] in
theorem extend_injective : Function.Injective (extendPoint (G := G) L) := by
  intro g h e
  apply Point.ext
  apply AlgHom.ext
  intro a
  apply (algebraMap K L).injective
  have he := congrArg (G.restrictPoint L L) e
  rw [extendPoint_eq,extendPoint_eq] at he
  exact congrArg (fun z : G.Point L => z.eval a) he

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] [IsAlgClosed L] in
def extendHom (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    G.Point K →* (G.extendField L).Point L :=
  (G.restrictPoint L L).symm.toMonoidHom.comp (Point.extend (Algebra.ofId K L))

def HasReps (red : G.Reductive) (x : Null (G.extendField L)) : Prop :=
  (∃ (z : G.lie) (g : (G.extendField L).Point L), x.val = localAd g (KernelField.vector L z)) ∧
    ∃ q : G.Point K, IsConj (expPoint (red.extendField L) x).val (extendPoint L q)

theorem cone_rep (red : G.Reductive) {z : G.lie} {g : (G.extendField L).Point L}
    (he : x.val = localAd g (KernelField.vector L z)) :
    ∃ hz : G.rsq z = 0, ConeForm red
      (ideal (G.coneAction red.smooth) (coneEval z hz)) x := by
  have e : (tr x g⁻¹).val = KernelField.vector L z := by
    change localAd g⁻¹ x.val = _
    rw [he,← localAd_mul,inv_mul_cancel,localAd_one]
  have hz : G.rsq z = 0 := by
    apply vector_injective L
    rw [← vector_rsq,← e,(tr x g⁻¹).property]
    rw [KernelField.vector,TensorProduct.tmul_zero,map_zero]
  let u : Null G := ⟨z,hz⟩
  let v := extendNull red L u
  have hx : localAd g v.val = x.val := by rw [he,show v.val = KernelField.vector L z from vector_null L red u]
  have hc := coneEval_translate (red.extendField L).smooth v.val v.property g x.property hx
  obtain ⟨hr,_⟩ := Geometric.reductions (R := L) red
  refine ⟨hz,?_⟩
  rw [ConeForm,cone_eq red.smooth,hc,translated ((G.extendField L).separating_of_smooth
    (red.extendField L).smooth)]
  exact ideal_map (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) (extendNull_apply red L u)

theorem group_rep (red : G.Reductive) {q : G.Point K}
    (h : IsConj (expPoint (red.extendField L) x).val (extendPoint L q)) :
    ∃ hq : q ^ 2 = 1, GroupForm red
      (ideal (G.involutionAction red.smooth) (involutionEval q hq)) x := by
  have hq : q ^ 2 = 1 := by
    apply extend_injective (L := L)
    change extendHom G L (q ^ 2) = extendHom G L 1
    rw [map_pow,map_one]
    obtain ⟨g,hg⟩ := isConj_iff.mp h
    change extendPoint L q ^ 2 = 1
    rw [← hg,conj_pow,(expPoint (red.extendField L) x).property,mul_one,mul_inv_cancel]
  let u : Invol G := ⟨q,hq⟩
  let v := extendGroup L u
  obtain ⟨g,hg⟩ := isConj_iff.mp h.symm
  have hc := involutionEval_translate (red.extendField L).smooth v.property
    (expPoint (red.extendField L) x).property g hg
  obtain ⟨_,hi⟩ := Geometric.reductions (R := L) red
  refine ⟨hq,?_⟩
  rw [GroupForm,groupIdeal,atE,hc,translated ((G.extendField L).separating_of_smooth
    (red.extendField L).smooth)]
  exact ideal_map (G.scalarI_extends L) (G.scalarI_point L red.smooth) (extendGroup_apply L u)

theorem HasReps.forms (r : HasReps red x) :
    ∃ (p : Null G) (q : Invol G), Forms red (ideal (G.coneAction red.smooth) (atNull p))
      (ideal (G.involutionAction red.smooth) (involutionEval q.val q.property)) x := by
  obtain ⟨⟨z,g,hz⟩,q,hq⟩ := r
  obtain ⟨hp,h⟩ := cone_rep red hz
  obtain ⟨hi,k⟩ := group_rep red hq
  exact ⟨⟨z,hp⟩,⟨q,hi⟩,h,k⟩

end
end PhaseTwo.OrbitField
