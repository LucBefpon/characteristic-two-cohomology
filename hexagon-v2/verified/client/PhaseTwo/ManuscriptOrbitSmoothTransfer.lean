import PhaseTwo.ManuscriptOrbitSmoothDimensionAt

/-!
# Reduction of the four smoothness tests to two vertices

For these irreducible affine varieties over an algebraically closed
field, the smooth point criterion compares the dimension of the
Zariski tangent space to the Krull dimension of the variety.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity

open _root_.PhaseTwo.EtaleNeighborhood

def SmoothAt (x : R →ₐ[K] K) : Prop := ringKrullDim R = finrank K (tangentSpace x)

variable {i m n' : ℕ}

theorem dimension_test [Algebra.FiniteType K R] [Algebra.FiniteType K B]
    (h : SchemeModelAt x (origin y i)) :
    finrank K (tangentSpace x) = finrank K (tangentSpace y) + i := by
  let := poly_type K (Fin i) B
  exact (scheme_iff.mp h).localIso.equal.dimension.trans (affine_dimension y i)

theorem cone_transfer (red : G.Reductive) (d : F.Data)
    {Q : AffineGroup K B} [Algebra.FiniteType K B]
    {V : Q.Flag} (dQ : V.Data)
    (hi : n^2 = 1) (h : Ordinary (G := G) (involutionEval n hi)
      (coneEval b.val b.property) Q i) (hd : dQ.D + i = d.D) :
    (SmoothAt (involutionEval n hi) ↔ finrank K (tangentSpace (atZero Q)) = dQ.D) ∧
    (SmoothAt (coneEval b.val b.property) ↔ finrank K (tangentSpace (atZero Q)) = dQ.D) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K Q.Cone := Algebra.FiniteType.of_surjective _ Q.polyD.restrict_surjective
  have ht := dimension_test h.2.1
  obtain ⟨hg,hl,_⟩ := dimensions red d
  unfold SmoothAt
  rw [hg,hl,h.2.2.1,ht,← hd]
  norm_cast
  simp [eq_comm]

omit [IsAlgClosed K] in
theorem ext_finite (red : G.Reductive) : Algebra.FiniteType K G.FirstExt := by
  let := G.T_finiteType
  exact Algebra.FiniteType.of_surjective (splitting red).symm.toAlgHom (splitting red).symm.surjective

theorem ext_tate (red : G.Reductive) :
    finrank K (tangentSpace (extMark red ⟨0,G.local_rsq_zero⟩)) =
      finrank K (tangentSpace (tateMark (1 : G.Point K) (one_pow _))) := by
  let := G.T_finiteType
  let := ext_finite red
  apply (EqualAt.of_equiv (splitting red) ?_).dimension
  apply AlgHom.ext
  intro a
  have he := expPoint_pullback_eq_splitting red ⟨0,G.local_rsq_zero⟩ a
  have hz : expPoint red ⟨0,G.local_rsq_zero⟩ = ⟨1,one_pow _⟩ := Subtype.ext (expPoint_zero red)
  rw [hz] at he
  change involutionEval _ _ (G.evalT (splitting red a)) = _
  rw [evalT_eq_tateEvaluation red,splitting_closed]
  exact he

theorem invariant_transfer (red : G.Reductive) (d : F.Data)
    {M : AffineGroup K B} [Algebra.FiniteType K B] (redM : M.Reductive)
    {D : M.Flag} (dM : D.Data) (hi : n^2 = 1)
    (h : Invariant red hi b redM i) (hd : dM.D + i = d.D) :
    let v := extMark redM ⟨0,M.local_rsq_zero⟩
    (SmoothAt (tateMark n hi) ↔ finrank K (tangentSpace v) = dM.D) ∧
    (SmoothAt (extMark red b) ↔ finrank K (tangentSpace v) = dM.D) := by
  intro v
  let := G.T_finiteType
  let := M.T_finiteType
  let := ext_finite red
  let := ext_finite redM
  have ht := dimension_test h.1
  have hx := dimension_test h.2
  obtain ⟨_,_,hg,hl⟩ := dimensions red d
  unfold SmoothAt
  rw [hg,hl,ht,hx,← ext_tate redM,← hd]
  norm_cast
  simp [v,eq_comm]

end PhaseTwo.ManuscriptOrbit.Smooth
