import PhaseTwo.GaloisCommutantScalars

/-! # The algebra of compatible scalar families as the rational commutant -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

variable [IsGalois K E] {C : Subalgebra K (Module.End K R)} (hC : s.Commutant C)
include hC

theorem scalar_mem (c : s.coefficients) : s.scalar c ∈ C :=
  (hC _).mpr ⟨c.val,s.scalar_pr c⟩

theorem commutant_range (T : Module.End K R) :
    T ∈ C ↔ ∃ c : s.coefficients, s.scalar c = T := by
  constructor
  · intro hT
    obtain ⟨c,hc⟩ := (hC T).mp hT
    refine ⟨⟨c,s.compatibility hc⟩,?_⟩
    apply GaloisProjection.base_injective E
    apply s.ext
    intro i
    rw [s.scalar_pr,hc]
  rintro ⟨c,rfl⟩
  exact s.scalar_mem hC c

theorem scalar_bijective : Function.Bijective
    (s.scalarHom.codRestrict C (s.scalar_mem hC)) := by
  constructor
  · intro c b h
    exact s.scalar_injective (congrArg Subtype.val h)
  intro T
  obtain ⟨c,hc⟩ := (s.commutant_range hC T.val).mp T.property
  exact ⟨c,Subtype.ext hc⟩

/-- The scalar entries of a ground operator in the geometric decomposition. -/
def commutantEquiv : C ≃ₐ[K] s.coefficients :=
  (AlgEquiv.ofBijective _ (s.scalar_bijective hC)).symm

theorem commutantEquiv_symm (c : s.coefficients) :
    ((s.commutantEquiv hC).symm c).val = s.scalar c := rfl

theorem scalar_commutantEquiv (T : C) :
    s.scalar (s.commutantEquiv hC T) = T.val :=
  congrArg Subtype.val ((s.commutantEquiv hC).symm_apply_apply T)

theorem commutantEquiv_apply (T : C) (i : I) :
    (s.pr i).comp (T.val.baseChange E) = (s.commutantEquiv hC T).val i • s.pr i := by
  rw [← s.scalar_commutantEquiv hC T,s.scalar_pr]

theorem commutant_commutes {T U : Module.End K R} (hT : T ∈ C) (hU : U ∈ C) :
    T.comp U = U.comp T := by
  let t : C := ⟨T,hT⟩
  let u : C := ⟨U,hU⟩
  have h : t * u = u * t := by
    apply (s.commutantEquiv hC).injective
    rw [map_mul,map_mul,mul_comm]
  exact congrArg Subtype.val h

end
end PhaseTwo.GaloisBlock.System
