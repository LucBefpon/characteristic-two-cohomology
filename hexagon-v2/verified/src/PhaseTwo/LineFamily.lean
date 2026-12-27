import PhaseTwo.LineFieldLevi

/-! # A natural integration on all perfect extensions of an arbitrary base -/
namespace PhaseTwo.LineFamily
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open SquarePair LineField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 940000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

abbrev Family (G : AffineGroup K A) :=
  ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [PerfectRing L 2],
    (G.Cone →ₐ[K] L) → (G.Involutions →ₐ[K] L)

def Natural (e : Family G) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [PerfectRing L 2]
    (M : Type) [Field M] [Algebra K M] [CharP M 2] [PerfectRing M 2]
    (u : L →ₐ[K] M) (p : G.Cone →ₐ[K] L), e M (u.comp p) = u.comp (e L p)

def canonical : Family G := fun L _ _ _ _ => points red L

theorem canonical_natural : Natural (canonical red) := by
  intro L _ _ _ _ M _ _ _ _ u p
  exact SquarePair.natural red u p

variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

def vectors : Null (G.extendField L) ≃ (G.Cone →ₐ[K] L) :=
  letI := (Geometric.reductions (R := L) red).1
  (nullPoints _).trans (FieldTest.points (G.scalarCone_extends L red.smooth)).symm

def involutions : {g : (G.extendField L).Point L // g^2 = 1} ≃ (G.Involutions →ₐ[K] L) :=
  letI := (Geometric.reductions (R := L) red).2
  (G.extendField L).involutionPoints.symm.trans (FieldTest.points (G.scalarI_extends L)).symm

variable [PerfectRing L 2]

def values (e : Family G) (x : Null (G.extendField L)) :=
  (involutions red L).symm (e L (vectors red L x))

theorem canonical_values :
    values red L (canonical red) = exp (red.extendField L) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  funext x
  apply (involutions red L).injective
  rw [values,Equiv.apply_symm_apply]
  apply (points_iff red _ _).mpr
  exact (paired_base red L _ _).mp (exp_paired (red.extendField L) x)

theorem values_injective {f g : Family G} (h : values red L f = values red L g) :
    f L = g L := by
  funext p
  obtain ⟨x,rfl⟩ := (vectors red L).surjective p
  exact (involutions red L).symm.injective (congrFun h x)

end
end PhaseTwo.LineFamily
