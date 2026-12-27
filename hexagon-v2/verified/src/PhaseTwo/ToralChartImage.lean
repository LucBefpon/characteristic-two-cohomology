import PhaseTwo.ToralParcel
import PhaseTwo.IntervalRealize

/-! # The exact image of the factored product over the orbit in the quotient -/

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


theorem factor_iff (c : CocharacterForm F w π ρ)
    (tp : TorusPosition F w π U S θ)
    (he : (expPoint redQ z).val = (fac.map sep).point (expPoint redM zM).val)
    (a : Fin (a_w w) → Kˣ) (b : Fin (s-a_w w) → Kˣ) (m : (Hull.scheme (fixed θ)).Point K) :
    On redQ z ((projection sep fac.central).point (c.factor U θ a b m)) ↔ On redM zM m := by
  rw [factor_projection c sep tp fac,on_conj_iff,image_iff (Interval.transfer sep fac) he]

theorem chart_image (c : CocharacterForm F w π ρ)
    (tp : TorusPosition F w π U S θ)
    (he : (expPoint redQ z).val = (fac.map sep).point (expPoint redM zM).val) (ι : Type) :
    FiberImage (S := S) (groupProjection redQ z)
      (c.chartValue U θ (groupProjection redM zM) ι)
      (OpenProduct.outer K ι _ _ _) := by
  refine ⟨groupProjection_surj redQ z,fun p => ?_,fun y x q hq => ?_⟩
  · rw [CocharacterForm.chartValue,CocharacterForm.factor_natural]
    have hpoint (a b) := (factor_iff c tp he a b
        (Point.extend p (⟨(OpenProduct.base K ι _ _ _).comp (groupProjection redM zM)⟩ :
          (Hull.scheme (fixed θ)).Point _))).mpr ⟨p.comp (OpenProduct.base K ι _ _ _),rfl⟩
    obtain ⟨q,hq⟩ := hpoint
      (fun i => Units.map p.toRingHom.toMonoidHom (OpenProduct.ta K ι _ _ _ i))
      (fun i => Units.map p.toRingHom.toMonoidHom (OpenProduct.tb K ι _ _ _ i))
    exact ⟨q,hq.symm⟩
  obtain ⟨⟨a,b,m⟩,hm⟩ := c.factor_surjective tp fac y
  change c.factor U θ a b m = y at hm
  subst y
  obtain ⟨g,hg⟩ := (factor_iff c tp he a b m).mp ⟨q,hq.symm⟩
  refine ⟨OpenProduct.specialize g x a b,?_,funext (OpenProduct.specialize_outer g x a b)⟩
  rw [c.chartValue_at,show g.comp (groupProjection redM zM) = m.eval from hg]

end
end PhaseTwo.Toral
