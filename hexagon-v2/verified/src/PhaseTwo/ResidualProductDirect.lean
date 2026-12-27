import PhaseTwo.ResidualProductSquares

/-!
# An algebraic product isomorphism before the inseparable substitution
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
    (U : N.Torus F.rank) (θ : N.Hom N) (ι : Type)

def directValue : N.Point (OpenProduct ι (a_w w) (s-a_w w) (Hull.Coord (fixed θ))) :=
  c.direct U θ (ta K ι _ _ _) (tb K ι _ _ _) ⟨base K ι _ _ _⟩

def directSubst : MvPolynomial ι B →ₐ[K] OpenProduct ι (a_w w) (s-a_w w) (Hull.Coord (fixed θ)) :=
  poly (c.directValue U θ ι).eval (OpenProduct.outer K ι _ _ _)

theorem directSubst_C (u : B) :
    c.directSubst U θ ι (MvPolynomial.C u) = (c.directValue U θ ι).eval u :=
  poly_C _ _ _

theorem directSubst_X (i : ι) :
    c.directSubst U θ ι (X i) = OpenProduct.outer K ι _ _ _ i :=
  poly_X _ _ _

variable {ι}

theorem directSubst_at (m : (Hull.scheme (fixed θ)).Point R) (x : ι → R)
    (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    (specialize m.eval x a b).comp (c.directSubst U θ ι) =
      poly (c.direct U θ a b m).eval x := by
  have he : Point.extend (specialize m.eval x a b) (c.directValue U θ ι) =
      c.direct U θ a b m := by
    rw [directValue,direct_natural,specialize_ta,specialize_tb]
    exact congrArg (c.direct U θ a b) (Point.ext (specialize_base m.eval x a b))
  rw [directSubst,comp_poly,← he]
  exact congrArg (poly _) (funext (specialize_outer m.eval x a b))

end CocharacterForm

namespace FactorUnits
variable [Infinite K] {c : CocharacterForm F w π ρ}
    (u : FactorUnits c (fixed θ) S) (sep : N.separating) (z : TorusPosition F w π U S θ)
    (f : Factors (fixed θ) S θ) (ι : Type)
include u sep z f

theorem directSubst_inj : Function.Injective (c.directSubst U θ ι) := by
  let y : N.Point (MvPolynomial ι B) := ⟨constants K ι B⟩
  let m : (Hull.scheme (fixed θ)).Point (MvPolynomial ι B) := ⟨y.eval.comp (u.core sep z f)⟩
  have h := c.directSubst_at U θ m X (evalUnits y u.first) (evalUnits y u.second)
  have he : c.direct U θ (evalUnits y u.first) (evalUnits y u.second) m = y :=
    u.direct_eta sep z f y
  have hi : poly y.eval X = AlgHom.id K (MvPolynomial ι B) := by
    apply poly_ext
    · intro b
      rw [poly_C]; rfl
    intro i
    rw [poly_X]; rfl
  rw [he,hi] at h
  intro x y hxy
  change AlgHom.id K _ x = AlgHom.id K _ y
  rw [← h,AlgHom.comp_apply,AlgHom.comp_apply,hxy]

variable [CharP K 2]

theorem directSubst_onto : Function.Surjective (c.directSubst U θ ι) := by
  let L := (c.directSubst U θ ι).range
  have hl (g : B) : (c.directValue U θ ι).eval g ∈ L :=
    ⟨MvPolynomial.C g,c.directSubst_C U θ ι g⟩
  obtain ⟨ha,hb,hm⟩ := u.direct_recover sep z f
    (ta K ι _ _ (Hull.Coord (fixed θ))) (tb K ι _ _ _) ⟨base K ι _ _ _⟩
  refine generated L (fun g => ?_) (fun i => ⟨X i,c.directSubst_X U θ ι i⟩) ?_ ?_
  · exact ⟨MvPolynomial.C (u.core sep z f g),(c.directSubst_C U θ ι _).trans
      (DFunLike.congr_fun hm g)⟩
  · exact fun i => units_mem (x := c.directValue U θ ι) (y := u.first i) (congrFun ha i) hl
  exact fun i => units_mem (x := c.directValue U θ ι) (y := u.second i) (congrFun hb i) hl

def directIso : MvPolynomial ι B ≃ₐ[K] OpenProduct ι (a_w w) (s-a_w w) (Hull.Coord (fixed θ)) :=
  AlgEquiv.ofBijective (c.directSubst U θ ι)
    ⟨u.directSubst_inj sep z f ι,u.directSubst_onto sep z f ι⟩

end FactorUnits

end
end PhaseTwo.Residual

