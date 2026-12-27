import PhaseTwo.HeightCommutantSplit
import PhaseTwo.HeightCommutantLayer

/-! # Transporting intertwining operators and complements of height layers -/
namespace PhaseTwo.HeightCommutant
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

section
variable {K A R M : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing M] [Algebra K M] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction M}

def transport (f : R ≃ₐ[K] M) (T : R →ₗ[K] R) : M →ₗ[K] M :=
  f.toLinearEquiv.toLinearMap.comp (T.comp f.symm.toLinearEquiv.toLinearMap)

theorem transport_apply (f : R ≃ₐ[K] M) (T : R →ₗ[K] R) (x : M) :
    transport f T x = f (T (f.symm x)) := rfl

theorem transport_intertwines {f : R ≃ₐ[K] M} (hf : RationalIso X Y f)
    {T : R →ₗ[K] R} (hT : X.rep.Intertwines X.rep T) :
    Y.rep.Intertwines Y.rep (transport f T) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  have hb : X.rep.action u (f.symm x) = f.symm (Y.rep.action u x) :=
    AlgebraAction.Equivariant.on_rep hf.backward u x
  refine (AlgebraAction.Equivariant.on_rep hf.forward u (T (f.symm x))).trans ?_
  rw [(Bar.FiniteGroup.intertwines_all _ _ _).mp hT,hb]
  rfl

end

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    {R : Type} [CommRing R] [Algebra K R] {X : G.frobeniusTwist.AlgebraAction R}
    [Algebra.FiniteType K A]
    {S : Type} [CommRing S] [Algebra L S] {e : R →+* S}
    {Y : (G.extendField L).AlgebraAction S} {p : GroundSection.Model d X Y e}
open GroundSection

omit [Algebra.FiniteType K A] in
theorem coordinate_iff (N : Normalization p) (i : d.Λ) (x : R) :
    N.coordinate i x = 0 ↔ (p.E (e x)).val.coeff i 1 = 0 := by
  have he := N.coord i x
  symm
  rw [← sq_eq_zero_iff,← value_apply,← he,mul_eq_zero,or_iff_left (N.nonzero _),
    map_eq_zero_iff _ (algebraMap K L).injective]

theorem coordinate_kernel (s : G.Smooth) (N : Normalization p)
    (T : R →ₗ[K] R)
    (hJ : ∀ m x, N.equiv s x ∈ piece d d.height m → N.equiv s (T x) ∈ piece d d.height m)
    (i : d.Λ) (x : R) (he : Eigen d i.val (p.E (e x))) (hx : N.coordinate i x = 0) :
    N.coordinate i (T x) = 0 := by
  have hv := weight_layer p.data i _ he ((coordinate_iff N i x).mp hx)
  have hu (m : ℤ) (y : GroundSection.Cartan d) (hy : y ∈ piece d d.height m) :
      transport (N.equiv s) T y ∈ piece d d.height m := by
    rw [transport_apply]
    apply hJ
    rwa [AlgEquiv.apply_symm_apply]
  have hh := other_layers (family d) (fun j => d.height j.val)
    (transport (N.equiv s) T) hu i (N.equiv s x)
    (fun j hj => (N.equiv_support s x j).mpr (hv j hj))
  rw [transport_apply,AlgEquiv.symm_apply_apply,N.equiv_support] at hh
  rw [coordinate_iff,hh,Pi.zero_apply]

end
end PhaseTwo.HeightCommutant
