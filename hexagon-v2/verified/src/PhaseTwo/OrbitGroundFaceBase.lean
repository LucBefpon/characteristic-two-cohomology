import PhaseTwo.OrbitGroundFaceStrict
import PhaseTwo.OrbitFieldTwistDegree

/-! # Scalar extension and degree compatibility of the ground-field graded restriction -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
variable [CharP K 2] [Algebra.FiniteType K A]
open OrbitField
variable {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
variable {E D : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
    {y : Null ((G.extendField E).extendField D)}
    (u : ConeForm (red.extendField E) (I.map (G.scalarCone E red.smooth)) y)
    (t : Forms (red.extendField E) (I.map (G.scalarCone E red.smooth))
      (J.map (G.scalarI E)) y)


theorem cone_base : Base (coneHeight c) (coneHeight u) (c.toForm u) :=
  half_height_base red (c.toForm_extends u) (c.toForm_representation u)

theorem coneDegree_base (q : ℕ) :
    extendSpace (cone_base c u).extends_theta (coneDegree c q) = coneDegree u q :=
  symbols_base (cone_base c u) (c.polynomial_toForm u q)

theorem restrictBar_base (a : G.H) :
    restrictBar u (G.scalarBarH E a) = c.toForm u (restrictBar c a) := by
  change u.fromExt ((G.extendField E).barExt _) = c.toForm u (c.fromExt (G.barExt a))
  rw [c.toForm_ext,G.scalarExt_bar]

theorem barArrow_base (a : (BarH red).Gr) :
    barArrow u ((BarH_base red E).theta a) = (cone_base c u).theta (barArrow c a) :=
  (BarH_base red E).theta_natural (cone_base c u) (restrictBar_base c u)
    (restrictBar_preserves c) (restrictBar_preserves u) a

omit [CharP K 2] [CharP E 2] in
theorem tensor_natural {C R S : Type} [CommRing C] [Algebra K C]
    [CommRing R] [Algebra E R] [CommRing S] [Algebra E S]
    {j : B →+* R} {k : C →+* S} (b : Scalar.Extends K E j) (v : Scalar.Extends K E k)
    (p : B →ₐ[K] C) (q : R →ₐ[E] S) (h : ∀ z, q (j z) = k (p z))
    (a : E ⊗[K] B) :
    q (b.equiv a) = v.equiv (Algebra.TensorProduct.map (AlgHom.id E E) p a) := by
  induction a using TensorProduct.inductionOn with
  | add a d ha hd => simp only [map_add,ha,hd]
  | tmul z a =>
    rw [Algebra.TensorProduct.map_tmul,b.equiv_tmul,v.equiv_tmul,map_smul,h]
    rfl

theorem barArrow_tensor (a : E ⊗[K] (BarH red).Gr) :
    barArrow u ((BarH_base red E).extends_theta.equiv a) =
      (cone_base c u).extends_theta.equiv
        (Algebra.TensorProduct.map (AlgHom.id E E) (barArrow c) a) :=
  tensor_natural (BarH_base red E).extends_theta (cone_base c u).extends_theta
    (barArrow c) (barArrow u) (barArrow_base c u) a

end
end PhaseTwo.OrbitGroundFace
