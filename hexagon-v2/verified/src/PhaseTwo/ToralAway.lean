import PhaseTwo.ToralLocal
import PhaseTwo.ToralComparison

/-! # The chart degree estimate after localization -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K]
  [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Rigidity PhaseTwo.Residual
variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {hs : Function.Surjective π} 
open CharTwo.OrbitLattice Module
variable {B : Type} [CommRing B] [Algebra K B] {N : AffineGroup K B}
    {U : N.Torus F.rank} {S : N.Torus s} {θ : N.Hom N} {j : N.Hom G}
    {D : (Hull.scheme (fixed θ)).Flag} {dM : D.Data} {m : (Hull.scheme (fixed θ)).Point K}
    {u : D.P ≃ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P} {ρ : F.P →ₗ[ℤ] D.P}
    {c : CocharacterForm F w π ρ}
    {C ι : Type} [CommRing C] [Algebra K C] {q : Hull.Coord (fixed θ) →ₐ[K] C}
open PhaseTwo.Residual.OpenProduct CharTwo.Degree

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K C] [IsDomain C]
open PhaseTwo.Chart



attribute [local instance] OpenProduct.domain

theorem substitution_degree_away (red : G.Reductive) (redN : N.Reductive) (d : F.Data) (dM : D.Data)
    {hρ : Function.Surjective ρ} (h : Anti F w n hs) (p : Plus F w n hρ)
    (z : TorusPosition F w π U S θ) (fac : Factors (fixed θ) S θ)
    (hj : ∀ t, j.point (U.τ t) = F.T.τ t) (hθ : j.comp θ = (AffineGroup.conjugate n).comp j)
    (hp : Relative F D π ρ v u (j.comp (Hull.incl (fixed θ))) n m)
    (hor : OrbitRing m q) (c : CocharacterForm F w π ρ)
    [Finite ι] {R : Type} [CommRing R] [Algebra K R] [IsDomain R]
    {t : OpenProduct ι (a_w w) (s - a_w w) C} [IsDomain (Localization.Away t)]
    (f : R →ₐ[K] Localization.Away t) (hf : Function.Injective f)
    (hle : ((loc K t).comp (c.substitution U θ q ι)).range ≤ f.range) :
    CharTwo.Degree.degree f.toRingHom hf * 2 ^ a_w v ≤ 2 ^ (a_w w + a_w u) := by
  obtain ⟨d'⟩ := factor_units redN z h p fac c
  have sep := N.separating_of_smooth redN.smooth
  have hg := substitution_generates d' sep z fac q hor.onto ι
  have hs' := d'.substitution_squares sep z ι hor.onto
  have hx := known_kernel d' sep z hj hθ hor red (fac.source redN) (d := d) (dM := dM) hp ι
  have hr : ∀ x ∈ (c.substitution U θ q ι).range, loc K t x ∈ f.range := by
    rintro _ ⟨y,rfl⟩
    exact hle ⟨y,rfl⟩
  have hd := degree_bound_away f hf hr hg hs' hx
  rw [← recordMap_rank c hp.nested,pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ hd

end
end PhaseTwo.Toral
