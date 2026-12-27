import PhaseTwo.ResidualProductContain

/-!
# Restriction to the local product of the two invariant spectra
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge
open MvPolynomial
variable {C D ι : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {p q : ℕ}

open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Orbit
open scoped TensorProduct
open Algebra.TensorProduct

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {red : G.Reductive} {x : Null G} {j : N.Hom G}

theorem CocharacterForm.invariant_range (c : CocharacterForm F w π ρ)
    (sep : N.separating) (z : TorusPosition F w π U S θ) (f : Factors (fixed θ) S θ)
    (hθ : j.comp θ = (conjugate n).comp j) (hi : n^2 = 1) (v : Motion G ι)
    (redM : (Hull.scheme (fixed θ)).Reductive) (zM : Null (Hull.scheme (fixed θ)))
    (φ : GroupCoord red x →ₐ[K] OpenProduct ι (a_w w) (s-a_w w) (GroupCoord redM zM))
    (hφ : φ.comp (groupProjection red x) =
      (c.graphValue U θ (groupProjection redM zM) v j n).eval) (g : groupRing red x) :
    φ g.val ∈ (OpenProduct.invariantMap ι (a_w w) (s-a_w w) (groupRing redM zM).val).range := by
  refine translated_product (e := j.comp (Hull.incl (fixed θ))) n
    (fun m => commute_fixed hθ f m) φ ?_ ?_ g
  · rw [AlgHom.comp_assoc,hφ]
    exact congrArg Point.eval (c.graph_origin U θ (groupProjection redM zM) v j n)
  obtain ⟨u,hu⟩ := c.graph_square (groupProjection redM zM) v sep z f hθ hi
  refine ⟨u,?_⟩
  rw [AlgHom.comp_assoc,hφ]
  exact congrArg Point.eval hu

end
end PhaseTwo.Residual

