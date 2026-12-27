import PhaseTwo.ManuscriptLatePGL4
import PhaseTwo.ManuscriptLateG2

/-! # Example 11.5, the reduced cone of pgl₄

The inclusion of psl₄ induces an isomorphism on reduced coordinate rings.
A linear retraction lifts polynomials. For injectivity, the toral quotient
annihilates all square-zero points, so the Nullstellensatz applies.
-/

namespace PhaseTwo.ManuscriptLate.PGLFour
noncomputable section
open CharTwo CharTwo.G2SL4 CharTwo.G2SL4.RestrictedLie CharTwo.DegreeTable MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 850000

variable (K : Type) [Field K] [CharP K 2]

abbrev size := Module.finrank K (pgl K)

def basis : Module.Basis (Fin (size K)) K (pgl K) := Module.finBasis K _

abbrev differential := (lie K).polyD (basis K)

abbrev Cone := (differential K).Cone

def pull : Cone K →ₐ[K] psl4Cone K :=
  pullCone (embed K) (psl4Basis K) (basis K)

theorem pull_surjective : Function.Surjective (pull K) := by
  obtain ⟨r,hr⟩ := (embed K).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (embed_injective K))
  let s : MvPolynomial (Fin 14) K →ₐ[K] MvPolynomial (Fin (size K)) K :=
    aeval fun i => polyLinear (basis K) (((psl4Basis K).coord i).comp r)
  have h : (pullQ (embed K) (psl4Basis K) (basis K)).comp s = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    dsimp only [s]
    rw [AlgHom.comp_apply,aeval_X,pullQ_linear,LinearMap.comp_assoc,hr,
      LinearMap.comp_id,polyLinear_coord]
    rfl
  intro b
  obtain ⟨p,rfl⟩ := (psl4D K).restrict_surjective b
  exact ⟨(differential K).restrict (s p),congrArg (psl4D K).restrict (DFunLike.congr_fun h p)⟩

omit [CharP K 2] in
private theorem character (f : MvPolynomial (Fin (size K)) K →ₐ[K] K) :
    ∃ x, f = polyAtVector (basis K) x := by
  let x := ∑ i, f (X i) • basis K i
  refine ⟨x,MvPolynomial.algHom_ext fun i => ?_⟩
  rw [polyAtVector_X]
  change f (X i) = (basis K).coord i x
  dsimp only [x]
  rw [map_sum]
  simp_rw [map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ i,ite_eq_left (Finset.mem_univ i)]

variable [IsAlgClosed K]

theorem pull_injective : Function.Injective (pull K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  obtain ⟨p,rfl⟩ := (differential K).restrict_surjective b
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (Vertex.vanishes_iff_radical K _ _).mp
  intro f hf
  obtain ⟨x,rfl⟩ := character K f
  obtain ⟨y,hy,rfl⟩ := square_zero K x (((lie K).polyD_atVector_equations (basis K) x).mp hf)
  have e := congrArg ((psl4RLie K).polyConeEval (psl4Basis K) y hy) hb
  rw [map_zero] at e
  change polyAtVector (psl4Basis K) y (pullQ (embed K) (psl4Basis K) (basis K) p) = 0 at e
  rw [polyAtVector_pullQ] at e
  exact e

def coneEquiv : Cone K ≃ₐ[K] psl4Cone K :=
  AlgEquiv.ofBijective (pull K) ⟨pull_injective K,pull_surjective K⟩

variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Example 11.5 in the matrix model Lie(PGL₄) = gl₄ / kI. -/
def g2ConeEquiv (red : G.Reductive) (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    Cone K ≃ₐ[K] G.Cone :=
  let L := AstraSprint.SL4.lieIsoPsl4_of_G2 red ht sc
  (coneEquiv K).trans
    ((equivPullCone L.restrictedEquiv.symm (psl4Basis K) G.lieBasis).symm.trans
      (groupPolyConeEquiv G))

end
end PhaseTwo.ManuscriptLate.PGLFour
