import PhaseTwo.DLineEmbedding
import PhaseTwo.ResidualSetup
import PhaseTwo.OrbitPair
import CharTwo.VertexSchemeNormal

/-! # The line in the center of the reduced stabilizer on every test ring -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}


open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.AffineGroup.AlgebraAction

theorem center_all {B : Type} [CommRing B] [Algebra K B] {D : AffineGroup K B}
    (f : D.Hom G) (hg : G.separating) (hd : D.separating)
    (h : ∀ (g : G.Point K) (x : D.Point K), g * f.point x * g⁻¹ = f.point x)
    (R : Type) [CommRing R] [Algebra K R] (p : D.Point R) :
    f.point p ∈ Subgroup.center (G.Point R) := by
  let j : D.Point (A ⊗[K] B) := ⟨includeRight⟩
  have proj {T : Type} [CommRing T] [Algebra K T] (g : G.Point T) (x : D.Point T) :
      Point.extend (productMap g.eval x.eval) (f.point j) = f.point x :=
    congrArg f.point (show Point.extend (productMap g.eval x.eval) j = x from
      Point.ext (AlgHom.ext (product_right _ _)))
  have he : f.universalConjugate = f.point j := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply hg.mixed_ext hd
    intro g x
    change (Point.extend (productMap g.eval x.eval) f.universalConjugate).eval a =
      (Point.extend (productMap g.eval x.eval) (f.point j)).eval a
    rw [f.universalConjugate_at,proj,h]
  apply Subgroup.mem_center_iff.mpr
  intro g
  have he' := f.universalConjugate_at g p
  rw [he,proj] at he'
  exact (mul_inv_eq_iff_eq_mul.mp he'.symm)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (x : Null G)

abbrev J := (G.coneAction red.smooth).stabilizer (coneEval x.val x.property)

theorem line_one : line red x 1 = (expPoint red x).val := by
  have he : scale x 1 = x := Subtype.ext (one_smul K x.val)
  rw [line,he]

theorem in_stabilizer (p : (additiveLine K).Point K) :
    (curve red x).point p ∈ J red x := by
  rw [J,mem_cone_stabilizer_iff,← stabilizer_expPoint_eq red x _,← linePoint_eval p,
    at_scalar,← line_one,← line_add,add_comm,line_add,mul_inv_cancel_right]

theorem in_center {u : (additiveLine K).Hom (Hull.scheme (J red x))}
    (hu : (Hull.incl _).comp u = curve red x)
    (R : Type) [CommRing R] [Algebra K R] (p : (additiveLine K).Point R) :
    u.point p ∈ Subgroup.center ((Hull.scheme (J red x)).Point R) := by
  apply center_all u (Hull.separating _) (additiveLine_separating K) _ R p
  intro g v
  apply Hull.point_inj
  rw [map_mul,map_mul,map_inv]
  have hv : (Hull.incl (J red x)).point (u.point v) = line red x (v.eval X) := by
    change ((Hull.incl _).comp u).point v = _
    rw [hu,← at_scalar,linePoint_eval]
  rw [hv]
  have hg : (Hull.incl (J red x)).point g ∈ J red x :=
    Residual.belongs (stabilizer_closed _ _) g
  exact expPoint_line_central red x ((mem_cone_stabilizer_iff red.smooth x.property _).mp hg) _

theorem central_embedding (hx : x.val ≠ 0) :
    ∃! u : (additiveLine K).Hom (Hull.scheme (J red x)),
      (Hull.incl _).comp u = curve red x ∧ u.ClosedImmersion ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (p : (additiveLine K).Point R),
        u.point p ∈ Subgroup.center ((Hull.scheme (J red x)).Point R) := by
  obtain ⟨u,hu,huniq⟩ := Residual.restrict_hull (curve red x)
    (additiveLine_separating K) (in_stabilizer red x)
  refine ⟨u,⟨hu,?_,in_center red x hu⟩,fun v hv => huniq v hv.1⟩
  have hf := closed red x hx
  rw [← hu] at hf
  intro b
  obtain ⟨a,ha⟩ := hf b
  exact ⟨(Hull.incl _).pull a,ha⟩


end
end PhaseTwo.DLine
