import PhaseTwo.ToralChartImage
import PhaseTwo.ToralDown

/-! # The discriminant does not vanish at the marked point -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {N : AffineGroup K B} {ι : Type}
variable {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P} {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r} {U : N.Torus F.rank} {S : N.Torus s} {θ : N.Hom N}
    {c : CocharacterForm F w π ρ}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    {sep : N.separating} {fac : Factors (fixed θ) S θ}
    [Algebra.FiniteType K (N.rightInvariants S.τ.range)]
    {redQ : (quotientGroup sep fac.central).Reductive} {z : Null (quotientGroup sep fac.central)}
    {redM : (Hull.scheme (fixed θ)).Reductive} {zM : Null (Hull.scheme (fixed θ))}


omit [Algebra.FiniteType K B] [Algebra.FiniteType K (N.rightInvariants S.τ.range)] in
theorem projection_origin [Algebra.FiniteType K A] (red : G.Reductive) (x : Null G) :
    (groupOne red x).comp (groupProjection red x) = G.ε :=
  AlgHom.ext (groupOne_apply red x)

omit [Algebra.FiniteType K B] in
theorem quotient_origin (redQ : (quotientGroup sep fac.central).Reductive)
    (z : Null (quotientGroup sep fac.central)) :
    (groupOne redQ z).comp (groupProjection redQ z) =
      N.ε.comp (N.rightInvariants S.τ.range).val := projection_origin redQ z

open OpenProduct

omit [Algebra.FiniteType K (N.rightInvariants S.τ.range)] in
theorem chart_origin (c : CocharacterForm F w π ρ) (U : N.Torus F.rank) (ι : Type)
    (redM : (Hull.scheme (fixed θ)).Reductive) (zM : Null (Hull.scheme (fixed θ))) :
    Point.extend (specialize (groupOne redM zM) (0 : ι → K) 1 1)
      (c.chartValue U θ (groupProjection redM zM) ι) = 1 := by
  rw [c.chartValue_at,projection_origin,c.factor_one,
    show (⟨(Hull.scheme (fixed θ)).ε⟩ : (Hull.scheme (fixed θ)).Point K) = 1 from rfl,map_one]

omit [Algebra.FiniteType K (N.rightInvariants S.τ.range)] in
theorem disc_origin (c : CocharacterForm F w π ρ) (U : N.Torus F.rank) (ι : Type)
    (redM : (Hull.scheme (fixed θ)).Reductive) (zM : Null (Hull.scheme (fixed θ))) (a : Frame S) :
    specialize (groupOne redM zM) (0 : ι → K) 1 1
      (discValue a (c.chartValue U θ (groupProjection redM zM) ι)) = 1 := by
  rw [discValue,← Point.extend_eval,chart_origin,Point.one_eval,Algebra.algebraMap_self_apply,a.disc_one]

end
end PhaseTwo.Toral
