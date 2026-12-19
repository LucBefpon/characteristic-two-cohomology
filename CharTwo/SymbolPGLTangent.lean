import CharTwo.SymbolPGLDiagonal
import CharTwo.SymbolSLCotangent

/-! # Lie coordinates over all test algebras for the adjoint form -/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type
variable {R : Type} [CommRing R] [Algebra K R]

def offPoint (b c : R) : Q K →ₐ[K] R :=
  (SL2.atMatrix K ![0,b,c]).comp (projection K).pullQ

theorem off_l (b c : R) : offPoint K b c (l K) = 0 := by
  rw [offPoint,AlgHom.comp_apply,pull_l,map_zero]

theorem off_u (b c : R) : offPoint K b c (u K) = b := by
  rw [offPoint,AlgHom.comp_apply,pull_u,SL2.atMatrix_u]
  rfl

theorem off_v (b c : R) : offPoint K b c (v K) = c := by
  rw [offPoint,AlgHom.comp_apply,pull_v,SL2.atMatrix_v]
  rfl

def tangentVector (y : Fin 3 → R) : B K →ₗ[K] R :=
  y 0 • (group K).vector ((Algebra.ofId K R).comp (diagonalPoint K)) +
    (group K).vector (offPoint K (y 1) (y 2))

theorem derives (y : Fin 3 → R) :
    DerivesAt (1 : (group K).Point R) (tangentVector K y) := by
  intro a b
  simp only [tangentVector,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    (group K).vector_derives _ a b]
  ring

def atVector (y : Fin 3 → R) : Q K →ₐ[K] R := (group K).ofVector (tangentVector K y)

theorem at_jet (y : Fin 3 → R) (z : B K) :
    atVector K y (J K z) = y 0 * algebraMap K R (diagonalPoint K (J K z)) +
      offPoint K (y 1) (y 2) (J K z) :=
  LinearMap.congr_fun ((group K).vector_ofVector (derives K y)) z

theorem at_l (y : Fin 3 → R) : atVector K y (l K) = y 0 := by
  rw [at_jet,diag_l,map_one,mul_one,off_l,add_zero]

theorem at_u (y : Fin 3 → R) : atVector K y (u K) = y 1 := by
  rw [at_jet,diag_u,map_zero,mul_zero,off_u,zero_add]

theorem at_v (y : Fin 3 → R) : atVector K y (v K) = y 2 := by
  rw [at_jet,diag_v,map_zero,mul_zero,off_v,zero_add]

def tangent (R : Type) [CommRing R] [Algebra K R] : (Q K →ₐ[K] R) ≃ (Fin 3 → R) where
  toFun p := ![p (l K),p (u K),p (v K)]
  invFun := atVector K
  left_inv p := jet_ext K (at_l K _) (at_u K _) (at_v K _)
  right_inv y := by
    funext i
    fin_cases i
    · exact at_l K y
    · exact at_u K y
    · exact at_v K y

def tangentMap : SL2.P3 K →ₐ[K] Q K := aeval ![l K,u K,v K]
theorem tangent_l : tangentMap K (X 0) = l K := aeval_X ![l K,u K,v K] 0
theorem tangent_u : tangentMap K (X 1) = u K := aeval_X ![l K,u K,v K] 1
theorem tangent_v : tangentMap K (X 2) = v K := aeval_X ![l K,u K,v K] 2

def cotangent : SL2.P3 K ≃ₐ[K] Q K :=
  AlgEquiv.ofAlgHom (tangentMap K) (atVector K (X : Fin 3 → SL2.P3 K)) (by
    apply jet_ext
    · rw [AlgHom.comp_apply,at_l,tangent_l,AlgHom.id_apply]
    · rw [AlgHom.comp_apply,at_u,tangent_u,AlgHom.id_apply]
    · rw [AlgHom.comp_apply,at_v,tangent_v,AlgHom.id_apply]) (by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.id_apply]
    fin_cases i
    · exact (congrArg _ (tangent_l K)).trans (at_l _ _)
    · exact (congrArg _ (tangent_u K)).trans (at_u _ _)
    · exact (congrArg _ (tangent_v K)).trans (at_v _ _))

def lieMap : (group K).lie →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi ![(group K).jetCovector (aa K),(group K).jetCovector (ab K),
    (group K).jetCovector (ac K)]

theorem lie_jet (z : (group K).lie) (f : B K) :
    (group K).model.atVector z (J K f) = z.val.lin f :=
  (group K).model.atVector_linear _ _

theorem lie_tangent (z : (group K).lie) :
    lieMap K z = tangent K K ((group K).model.atVector z) := by
  funext i
  fin_cases i
  · exact (lie_jet K z (aa K)).symm
  · exact (lie_jet K z (ab K)).symm
  · exact (lie_jet K z (ac K)).symm

def lie : (group K).lie ≃ₗ[K] (Fin 3 → K) := by
  apply LinearEquiv.ofBijective (lieMap K)
  constructor
  · intro x y h
    rw [lie_tangent,lie_tangent] at h
    have he := (tangent K K).injective h
    apply Subtype.ext
    apply Dual.ext
    intro z
    rw [←lie_jet,←lie_jet,he]
  intro y
  let p := atVector K y
  let z : (group K).lie := ⟨Dual.ofLin (group K) ((group K).vector p),
    (group K).vector_derives p⟩
  refine ⟨z,?_⟩
  funext i
  fin_cases i
  · exact at_l K y
  · exact at_u K y
  · exact at_v K y

theorem dimension : Module.finrank K (group K).lie = 3 :=
  (lie K).finrank_eq.trans (by simp)

end
end CharTwo.PGL2
