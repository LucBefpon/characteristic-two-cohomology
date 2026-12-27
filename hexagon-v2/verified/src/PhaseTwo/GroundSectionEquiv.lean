import PhaseTwo.GroundSectionExtend

/-! # Surjectivity on regular sections, without any root extraction over K -/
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
variable [Algebra.FiniteType K A] (s : G.Smooth)

include s in
theorem incl_mem (i : d.Λ) (f : (family d).space i) :
    (family d).incl i f ∈ (N.hom s).range := by
  classical
  obtain ⟨h,hh,he⟩ := (induced_iff (d := d) i.val f.val).mp f.property
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (N.scale i) (by decide : 0 < 2)
  let y : d.cartanFamily.space i := ⟨a • h,Submodule.smul_mem _ _ hh⟩
  obtain ⟨z,hz⟩ := p.E.surjective (d.cartanFamily.incl i y)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  apply (AlgHom.mem_range _).mpr
  refine ⟨p.geo.scalar.part u z,?_⟩
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  change N.entry j _ = ((family d).incl i f).val.coeff j
  apply N.entry_of_geometric s u hu
  intro g
  rw [value_apply,hz,IndexedAlgebra.incl_val,IndexedAlgebra.incl_val,coeff_single,coeff_single]
  by_cases hj : j = i
  · rw [hj,Finsupp.single_eq_same,Finsupp.single_eq_same,he]
    change (a • h g) ^ 2 = _
    rw [smul_eq_mul,mul_pow,ha,mul_comm]
  rw [Finsupp.single_eq_of_ne hj,Finsupp.single_eq_of_ne hj,map_zero,
    Pi.zero_apply,zero_mul,zero_pow (by decide : 2 ≠ 0)]

include s in
theorem hom_surjective : Function.Surjective (N.hom s) := by
  intro y
  apply (AlgHom.mem_range _).mp
  rw [← (family d).total y]
  exact Subalgebra.sum_mem _ fun i _ => N.incl_mem s i _

def equiv : R ≃ₐ[K] Cartan d :=
  AlgEquiv.ofBijective (N.hom s) ⟨N.hom_injective s,N.hom_surjective s⟩

theorem equiv_entry (x : R) (i : d.Λ) : (N.equiv s x).val.coeff i = N.entry i x := rfl

theorem equiv_support (x : R) (i : d.Λ) :
    (N.equiv s x).val.coeff i = 0 ↔ (p.E (e x)).val.coeff i = 0 :=
  N.entry_zero_iff s i x

end Normalization
end
end PhaseTwo.GroundSection
