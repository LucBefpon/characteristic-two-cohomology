import CharTwo.LocalLawSplit

/-!
# Two elementary restricted Lie algebra operations

A central toral line can be divided out without changing cohomology.
A direct summand with zero restricted square adds polynomial variables.
Both statements are algebra isomorphisms of the cohomology quotients.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false
open MvPolynomial

namespace Coordinates
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (D : Differential K A) (e : B ≃ₐ[K] A)

def differential : Differential K B where
  d := Derivation.mk' (e.symm.toLinearMap.comp (D.d.toLinearMap.comp e.toLinearMap)) (by
    intro a b
    change e.symm (D.d (e (a*b))) = a • e.symm (D.d (e b)) + b • e.symm (D.d (e a))
    rw [map_mul,D.product,map_add,map_mul,map_mul,AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply,smul_eq_mul,smul_eq_mul])
  sq x := by
    change e.symm (D.d (e (e.symm (D.d (e x))))) = 0
    rw [AlgEquiv.apply_symm_apply,D.sq,map_zero]

def chain : ChainEquiv (differential D e) D where
  e := e
  chain _ := (e.apply_symm_apply _).symm

end Coordinates

namespace Law
variable {K W U V I J L : Type} [Field K]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {P : Law K W I} {S : Law K U J}
    [Fintype I] [Fintype J] [Fintype L]

/-- Projection with a central toral kernel of dimension one. -/
structure CentralToral (P : Law K W I) (S : Law K U J) (e : (K × U) ≃ₗ[K] W) : Prop where
  proj : P.Scaled S (snd e) 1
  central : ∀ c : K, ∀ y : U, P.sq (e (c,y)) = e (c^2,0) + P.sq (e (0,y))

namespace CentralToral
variable {e : (K × U) ≃ₗ[K] W} (h : P.CentralToral S e)

def term (P : Law K W I) (S : Law K U J) (e : (K × U) ≃ₗ[K] W) : Q J K :=
  S.pull P (sec e) (P.D.d (P.linear (fst e)))

include h

theorem line_diff :
    P.D.d (P.linear (fst e)) = (P.linear (fst e))^2 + P.pull S (snd e) (term P S e) := by
  have hm := derivation_homogeneous _ 1 P.quadratic (P.linear_hom (fst e))
  apply P.ext (le_refl 2) hm (((P.linear_hom _).pow 2).add (P.pull_hom S _
    (S.pull_hom P _ hm)))
  intro w
  obtain ⟨⟨c,y⟩,rfl⟩ := e.surjective w
  rw [P.d_linear,map_add,map_pow,P.linear_eval,P.pull_eval,S.pull_eval,P.d_linear,
    h.central,map_add,fst_apply,fst_apply,snd_apply,sec_apply]

theorem const (b : Q J K) :
    (Coordinates.differential P.D (P.lineEquiv S e)).d (_root_.Polynomial.C b) =
      _root_.Polynomial.C (S.D.d b) := by
  apply (P.lineEquiv S e).injective
  rw [← show _ = P.lineEquiv S e ((Coordinates.differential P.D (P.lineEquiv S e)).d
      (_root_.Polynomial.C b)) from (Coordinates.chain P.D (P.lineEquiv S e)).chain _,
    show (Coordinates.chain P.D (P.lineEquiv S e)).e = P.lineEquiv S e from rfl,lineEquiv_C,lineEquiv_C,
    h.proj.chain,one_smul]

theorem slope :
    (Coordinates.differential P.D (P.lineEquiv S e)).d _root_.Polynomial.X =
      _root_.Polynomial.X^2 + _root_.Polynomial.C (term P S e) := by
  apply (P.lineEquiv S e).injective
  rw [← show _ = P.lineEquiv S e ((Coordinates.differential P.D (P.lineEquiv S e)).d _root_.Polynomial.X)
      from (Coordinates.chain P.D (P.lineEquiv S e)).chain _,
    show (Coordinates.chain P.D (P.lineEquiv S e)).e = P.lineEquiv S e from rfl,map_add,map_pow,lineEquiv_C,
    lineEquiv_X,h.line_diff]

variable [CharP K 2]

def cohom : S.D.H ≃ₐ[K] P.D.H :=
  (ToralVariable.cohom h.const h.slope).trans (Coordinates.chain P.D (P.lineEquiv S e)).cohomology

end CentralToral

/-- Restricted direct product with a zero-square summand. -/
def ZeroExtension (P : Law K W I) (S : Law K U J) (e : (V × U) ≃ₗ[K] W) : Prop :=
  ∀ (v : V) (u : U), P.sq (e (v,u)) = e (0,S.sq u)

namespace ZeroExtension
variable {e : (V × U) ≃ₗ[K] W} (h : P.ZeroExtension S e) (B : Module.Basis L K V)
include h

omit [Fintype I] [Fintype J] in
theorem proj : P.Scaled S (snd e) 1 := by
  intro w
  obtain ⟨⟨v,u⟩,rfl⟩ := e.surjective w
  rw [snd_apply,h,snd_apply,one_smul]

omit [Fintype J] in
theorem vanishes (f : V →ₗ[K] K) : P.D.d (P.linear (f.comp (fst e))) = 0 := by
  apply P.ext (le_refl 2) (derivation_homogeneous _ 1 P.quadratic (P.linear_hom _))
    (isHomogeneous_zero _ _ _)
  intro w
  obtain ⟨⟨v,u⟩,rfl⟩ := e.surjective w
  rw [map_zero,P.d_linear,LinearMap.comp_apply,h,fst_apply,map_zero]

def chain : ChainEquiv (Polynomial.extension L S.D) P.D where
  e := P.splitting S B e
  chain p := by
    induction p using MvPolynomial.induction_on with
    | C b =>
      rw [Polynomial.extension_C,splitting_C,splitting_C,h.proj.chain,one_smul]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | mul_X x i hx =>
      rw [map_mul,Differential.product,hx,splitting_X,h.vanishes,mul_zero,zero_add,
        Differential.product,Polynomial.extension_X,mul_zero,zero_add,map_mul,splitting_X]

def cohom : P.D.H ≃ₐ[K] MvPolynomial L S.D.H :=
  (h.chain B).cohomology.symm.trans (Polynomial.cohomEquiv L S.D)

end ZeroExtension
end Law
end
end CharTwo.Local
