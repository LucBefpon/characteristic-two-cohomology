import PhaseTwo.MultiplicityLocalGrowth

/-!
# The linear symbol of the affine-line variable is regular

The proof on homogeneous elements uses division by the variable.
Projection onto a single graded piece gives the full assertion.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]
open Polynomial
variable {x : R →ₐ[K] K}

def lineSymbol (x : R →ₐ[K] K) : Tangent (RingHom.ker (line x)) :=
  term (adic (RingHom.ker (line x))) 1 X (by rw [adic,pow_one]; exact line_X x)

theorem lineSymbol_piece (x : R →ₐ[K] K) :
    lineSymbol x ∈ piece K (RingHom.ker (line x)) 1 :=
  mem_piece.mpr ⟨_,_,rfl⟩

theorem lineSymbol_regular (x : R →ₐ[K] K) (z : Tangent (RingHom.ker (line x)))
    (h : lineSymbol x * z = 0) : z = 0 := by
  apply gr_ext_zero
  intro q
  have hp := project_mul (lineSymbol_piece x) z q
  obtain ⟨p,hp',he⟩ := mem_piece.mp (project_piece (K := K) q z)
  rw [h,map_zero,← he] at hp
  have hz := hp.symm
  rw [lineSymbol,term_mul,term_eq_zero_iff,adic,Nat.one_add] at hz
  rw [← he,term_eq_zero_iff]
  exact (line_order_X x p (q+1)).mp hz

def embedConstant (x : R →ₐ[K] K) :
    Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker (line x)) :=
  gradedArrow (line_const x)

theorem line_zero_point (x : R →ₐ[K] K) : x.comp (constant K) = line x := rfl

def projectConstant (x : R →ₐ[K] K) :
    Tangent (RingHom.ker (line x)) →ₐ[K] Tangent (RingHom.ker x) :=
  gradedArrow (line_zero_point x)

theorem projectConstant_embed (x : R →ₐ[K] K) (z : Tangent (RingHom.ker x)) :
    projectConstant x (embedConstant x z) = z := by
  induction z using gr_induction _ with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | hom i a ha =>
    rw [embedConstant,projectConstant,gradedArrow_term,gradedArrow_term]
    exact term_congr _ (coeff_C_zero)

theorem projectConstant_X (x : R →ₐ[K] K) : projectConstant x (lineSymbol x) = 0 := by
  rw [lineSymbol,projectConstant,gradedArrow_term,term_eq_zero_iff]
  change (X : R[X]).coeff 0 ∈ _
  rw [coeff_X_zero]
  exact Ideal.zero_mem _

def lineMap (x : R →ₐ[K] K) :
    Polynomial (Tangent (RingHom.ker x)) →ₐ[K] Tangent (RingHom.ker (line x)) :=
  eval₂AlgHom (embedConstant x) (lineSymbol x) (fun _ => Commute.all _ _)

theorem lineMap_C (x : R →ₐ[K] K) (a : Tangent (RingHom.ker x)) :
    lineMap x (C a) = embedConstant x a := eval₂_C _ _

theorem lineMap_X (x : R →ₐ[K] K) : lineMap x X = lineSymbol x := eval₂_X _ _

theorem project_lineMap (x : R →ₐ[K] K) (p : Polynomial (Tangent (RingHom.ker x))) :
    projectConstant x (lineMap x p) = p.coeff 0 := by
  have he : (projectConstant x).comp (lineMap x) = constant K := by
    apply algHom_ext'
    · apply AlgHom.ext
      intro a
      change projectConstant x (lineMap x (C a)) = (C a).coeff 0
      rw [lineMap_C,projectConstant_embed,coeff_C_zero]
    change projectConstant x (lineMap x X) = X.coeff 0
    rw [lineMap_X,projectConstant_X,coeff_X_zero]
  exact DFunLike.congr_fun he p

theorem lineMap_injective (x : R →ₐ[K] K) : Function.Injective (lineMap x) := by
  rw [injective_iff_map_eq_zero]
  intro p
  induction p using Polynomial.recOnHorner with
  | M0 => exact fun _ => rfl
  | MC p a hp ha _ =>
    intro he
    have ht := project_lineMap x (p + C a)
    rw [he,map_zero,coeff_add,hp,zero_add,coeff_C_zero] at ht
    exact (ha ht.symm).elim
  | MX p _ ih =>
    intro he
    rw [map_mul,lineMap_X,mul_comm] at he
    rw [ih (lineSymbol_regular x _ he),zero_mul]

end
end PhaseTwo.Multiplicity
