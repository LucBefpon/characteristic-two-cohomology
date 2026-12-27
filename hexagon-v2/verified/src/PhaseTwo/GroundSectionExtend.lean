import PhaseTwo.GroundSectionRing

/-! # The scalar extension of every ground section coordinate -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}
namespace Normalization
variable {p : Model d X Y e} (N : Normalization p)
open AddMonoidAlgebra

def extended (i : d.Λ) : S →ₗ[L] L ⊗[K] Relative.Twist K A :=
  ((N.entry i).baseChange L).comp p.geo.scalar.equiv.symm.toLinearMap

theorem extended_entry (i : d.Λ) (x : R) :
    N.extended i (e x) = (1:L) ⊗ₜ[K] N.entry i x := by
  change (N.entry i).baseChange L (p.geo.scalar.equiv.symm (e x)) = _
  rw [← p.geo.scalar.equiv_one,AlgEquiv.symm_apply_apply,LinearMap.baseChange_tmul]

theorem extended_value (i : d.Λ) (z : S) (g : (G.extendField L).Point L) :
    points G L (N.extended i z) g * N.scale i = value p i g z := by
  obtain ⟨u,hu⟩ := p.geo.scalar.expand z
  rw [← hu,map_sum,map_sum,Finset.sum_apply,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,N.extended_entry,points_one,Pi.smul_apply,smul_mul_assoc,
    N.entry_value,map_smul]

variable [Algebra.FiniteType K A] (s : G.Smooth)

include s in
theorem entry_of_geometric (u : L →ₗ[K] K) (hu : u 1 = 1) (i : d.Λ)
    (z : S) (f : Relative.Twist K A)
    (he : ∀ g, value p i g z = evaluate G L f g * N.scale i) :
    N.entry i (p.geo.scalar.part u z) = f := by
  have ht : N.extended i z = (1:L) ⊗ₜ[K] f := by
    apply points_injective s
    rw [points_one]
    funext g
    apply mul_right_cancel₀ (N.nonzero i)
    rw [N.extended_value,he]
  let b := Scalar.Extends.original K L (Relative.Twist K A)
  rw [HeightGraded.part_linear p.geo.scalar b (N.entry i) (N.extended i)
    (N.extended_entry i) u z,ht]
  have hv : b.part u ((1:L) ⊗ₜ[K] f) = u 1 • f := b.part_apply _ _
  rw [hv,hu,one_smul]

include s in
theorem hom_injective : Function.Injective (N.hom s) := by
  intro x y he
  have hh (i : d.Λ) : N.entry i x = N.entry i y :=
    congrArg (fun z : Cartan d => z.val.coeff i) he
  apply p.geo.scalar.injective
  apply p.E.injective
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  funext g
  apply frobenius_inj L 2
  change value p i g (e x) = value p i g (e y)
  rw [← N.entry_value,← N.entry_value,hh]

end Normalization
end
end PhaseTwo.GroundSection
