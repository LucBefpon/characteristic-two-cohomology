import PhaseTwo.ResidualProductOpen

/-!
# Pullback along the factorization crossed with affine space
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

open OpenProduct

namespace CocharacterForm
variable [Infinite K] (c : CocharacterForm F w π ρ)
    (U : N.Torus F.rank) (θ : N.Hom N) (e : Hull.Coord (fixed θ) →ₐ[K] C) (ι : Type)

def chartValue : N.Point (OpenProduct ι (a_w w) (s-a_w w) C) :=
  c.factor U θ (ta K ι _ _ C) (tb K ι _ _ C) ⟨(base K ι _ _ C).comp e⟩

def substitution : MvPolynomial ι B →ₐ[K] OpenProduct ι (a_w w) (s-a_w w) C :=
  poly (c.chartValue U θ e ι).eval (OpenProduct.outer K ι _ _ C)

theorem substitution_C (u : B) :
    c.substitution U θ e ι (MvPolynomial.C u) = (c.chartValue U θ e ι).eval u :=
  poly_C _ _ _

theorem substitution_X (i : ι) :
    c.substitution U θ e ι (X i) = OpenProduct.outer K ι _ _ C i :=
  poly_X _ _ _

variable {ι}

theorem chartValue_at (g : C →ₐ[K] R) (x : ι → R)
    (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    Point.extend (specialize g x a b) (c.chartValue U θ e ι) =
      c.factor U θ a b ⟨g.comp e⟩ := by
  rw [chartValue,factor_natural,specialize_ta,specialize_tb]
  apply congrArg (c.factor U θ a b)
  apply Point.ext
  exact (AlgHom.comp_assoc _ _ _).symm.trans (congrArg (·.comp e) (specialize_base g x a b))

theorem substitution_at (g : C →ₐ[K] R) (x : ι → R)
    (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    (specialize g x a b).comp (c.substitution U θ e ι) =
      poly (c.factor U θ a b ⟨g.comp e⟩).eval x := by
  rw [substitution,comp_poly,← c.chartValue_at U θ e g x a b]
  exact congrArg (poly _) (funext (specialize_outer g x a b))

end CocharacterForm

end
end PhaseTwo.Residual

