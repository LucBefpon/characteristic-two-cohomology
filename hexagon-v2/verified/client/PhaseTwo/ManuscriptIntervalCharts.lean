import PhaseTwo.ManuscriptIntervalPointed
import PhaseTwo.ManuscriptIntervalPresented

/-! # Corollary 9.4. The four principal-open restrictions with all ambient marks -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Slice _root_.PhaseTwo.Spectrum
open _root_.PhaseTwo.Interval CharTwo.Extension.OrbitGeometry
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}
variable {x₀ : Null G} {c : GroupCoord red x →ₐ[K] K} {y₀ : G.Point K}
    {v₀ : F.P ≃ₗ[ℤ] F.P} {k₀ : GroupCoord red x₀ →ₐ[K] K}
variable {Lx : Coord x.property →ₐ[K] K} {a : F.P} {p : d.RootGroups}
open CharTwo.Lattice
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}


open CharTwo.Vertex CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open _root_.PhaseTwo.CReview _root_.PhaseTwo.ManuscriptOrbit.Models
open scoped Classical
universe u
variable {I J : Finset F.P}


variable {Q : AffineGroup K B} [Algebra.FiniteType K B] {redQ : Q.Reductive} {z : Null Q}
    {M : AffineGroup K C} [Algebra.FiniteType K C] {redM : M.Reductive} {zM : Null M}
    {l : ℕ} {hi : n^2 = 1}

/-- The four entries of (models) together with the Cartesian diagrams
of Corollary 9.4. The marks on the full four spectra are explicit. -/
structure Charts (k : GroupCoord red x →ₐ[K] K) (Lx : Coord x.property →ₐ[K] K)
    (n : G.Point K) (hi : n^2 = 1) (x₀ : Null G) (redQ : Q.Reductive) (z : Null Q)
    (redM : M.Reductive) (zM : Null M) (l : ℕ) : Prop where
  involutions : AtMarks (groupRes red x) (groupRes redQ z) k (groupOne redQ z)
    (involutionEval n hi) (involutionEval (1 : Q.Point K) (one_pow 2)) l
  nullcone : AtMarks (quotient x.property) (quotient z.property) Lx (lieOrigin redQ z)
    (coneEval x₀.val x₀.property) (coneEval (G := Q) 0 Q.local_rsq_zero) l
  tate : AtMarks (tateRes red x) (tateRes redM zM) (groupMark k)
    (groupMark (groupOne redM zM)) (tateMark n hi) (tateMark (1 : M.Point K) (one_pow 2)) l
  ext : AtMarks (extRes red x) (extRes redM zM) (lieMark red Lx)
    (lieMark redM (lieOrigin redM zM)) (extMark red x₀) (extMark redM ⟨0,M.local_rsq_zero⟩) l

theorem Four.charts (h : Four k Lx redQ z redM zM l) (hm : Marked k Lx n hi x₀) :
    Charts k Lx n hi x₀ redQ z redM zM l := by
  let : Algebra.FiniteType K Q.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective Q.σ)
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let : Algebra.FiniteType K Q.Cone := Algebra.FiniteType.of_surjective _ Q.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let := G.H_finiteType
  let := M.H_finiteType
  let := Algebra.FiniteType.of_surjective G.barExt.toAlgHom G.barExt.surjective
  let := Algebra.FiniteType.of_surjective M.barExt.toAlgHom M.barExt.surjective
  let := Algebra.FiniteType.of_surjective (splitting red).toAlgHom (splitting red).surjective
  let := Algebra.FiniteType.of_surjective (splitting redM).toAlgHom (splitting redM).surjective
  have hQ := marked_origin redQ z
  have hM := marked_origin redM zM
  exact ⟨h.involutions.atMarks hm.involutions hQ.involutions,
    h.nullcone.atMarks hm.nullcone hQ.nullcone,h.tate.atMarks hm.tate hM.tate,
    h.ext.atMarks hm.ext hM.ext⟩

end
end PhaseTwo.ManuscriptInterval
