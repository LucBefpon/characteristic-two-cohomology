import PhaseTwo.OrbitFieldInitialDegree

/-! # Identifying the two vertex ideals and the whole polynomial grading -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
open CharTwo.AffineGroup.OrbitRank
open Multiplicity MvPolynomial

theorem GroupForm.identity_ker : RingHom.ker g.identity = nZ J := by
  have h : (nZ J).map g.presentation.base =
      nZ (groupIdeal (red.extendField L) x) := vertex_map g
  ext a
  rw [← g.presentation.scalar_quotient.map_mem_iff,OrbitFieldLength.ideal_base g.presentation.scalar_quotient g.identity,
    g.lift_identity,group_ideal_eq,← g.presentation.scalar_quotient.map_mem_iff (I := nZ J),h]

theorem origin_constant (G : AffineGroup K A) (p : G.Q) :
    G.model.atVector 0 p = p.constantCoeff := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [constantCoeff_C]
    exact (G.model.atVector 0).commutes c
  | add p q hp hq => rw [map_add,hp,hq,map_add]
  | mul_X p i _ => rw [map_mul,G.model.atVector_X,map_zero,Finsupp.zero_apply,mul_zero,
      map_mul,constantCoeff_X,mul_zero]

namespace Forms

theorem vertex_graded : Graded (RingHom.ker f.vertexMap) := by
  let := f.cone.prime
  let := f.vertexMap.toRingHom.domain_nontrivial
  let : CharP (Tangent (nZ J)) 2 := (Algebra.charP_iff K _ 2).mp inferInstance
  exact Graded.of_squares f.vertex_zero

def grading := vertexGrading f.vertex_surj f.vertex_graded

theorem projection (q : ℕ) (p : G.Q) :
    f.grading.proj q (lieRestrict I p) = lieRestrict I (homogeneousComponent q p) := by
  have he (r : G.Q) : f.vertexMap (initialMap G J r) = lieRestrict I r := f.vertex_initial r
  rw [← he,grading,vertex_projection,initial_component,he]

theorem proj_zero (a : G.Cone ⧸ I) :
    f.grading.proj 0 a = algebraMap K _ (f.cone.origin a) := by
  obtain ⟨p,rfl⟩ := lie_onto I a
  rw [f.projection,homogeneousComponent_zero,ConeForm.origin_apply,origin_constant]
  exact (lieRestrict I).commutes _

theorem origin_ker : RingHom.ker f.cone.origin = Multiplicity.vertex f.vertexMap := by
  ext a
  rw [RingHom.mem_ker,vertex_mem f.vertex_surj]
  constructor
  · intro ha
    obtain ⟨z,rfl⟩ := f.vertex_surj a
    have hz := f.proj_zero (f.vertexMap z)
    rw [grading,vertex_projection,ha,map_zero] at hz
    refine ⟨z - proj (adic (nZ J)) 0 z,?_,?_⟩
    · rw [map_sub,project_eq (project_piece (K := K) 0 z),sub_self]
    rw [map_sub,hz,sub_zero]
  rintro ⟨z,hz,rfl⟩
  have he := f.proj_zero (f.vertexMap z)
  rw [grading,vertex_projection,hz,map_zero] at he
  have eq := congrArg f.cone.origin he
  rw [map_zero,AlgHom.commutes,Algebra.algebraMap_self_apply] at eq
  exact eq.symm

theorem compares :
    Cone.Compares K (RingHom.ker f.group.identity) (RingHom.ker f.cone.origin) := by
  let := f.cone.prime
  rw [GroupForm.identity_ker,f.origin_ker]
  exact Cone.at_vertex f.vertex_surj f.vertex_graded f.vertex_zero

end Forms
end
end PhaseTwo.OrbitField
