import QuotAtlasChartRings

/-! A residue field test for the diagonal between two principal charts.
The equations identify the two entire ring maps from R, which is
stronger than equality of their kernels. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.AffineGroup CharTwo.OrbitOpen
open Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R E D : Type} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field D] [Algebra K D] {T B : Subalgebra K E} [Algebra R T] [IsScalarTower R T E]
    [Algebra R B] [IsScalarTower R B E] {p : PrimeSpectrum R}

theorem included_coord (h : T ≤ Base.rings K R E p) (r : R) :
    Subalgebra.inclusion h (algebraMap R T r) = Sections.coord K E p r :=
  Subtype.ext (IsScalarTower.algebraMap_apply R T E r).symm

theorem factor_residue (b c : R) [IsLocalization.Away b T] [IsLocalization.Away c B]
    [IsScalarTower K R T] (a : T ≤ Base.rings K R E p) (d : B ≤ Base.rings K R E p)
    (v : T ⊗[K] B →ₐ[K] D)
    (h : ∀ r : R, v (includeLeft (S := K) (algebraMap R T r)) = v (includeRight (algebraMap R B r)))
    (hu : ∀ r : R, IsUnit (v (includeLeft (S := K) (algebraMap R T r))) ↔ r ∉ p.asIdeal) :
    ∃ u : Base.rings K R E p →ₐ[K] D, IsLocalHom u ∧
      u.comp (productMap (Subalgebra.inclusion a) (Subalgebra.inclusion d)) = v := by
  let w := (v.comp (includeLeft (S := K))).comp (IsScalarTower.toAlgHom K R T)
  obtain ⟨u,⟨hl,he⟩,_⟩ := coord_lift (E := E) p w hu
  refine ⟨u,hl,Algebra.TensorProduct.ext ?_ ?_⟩
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    apply RingHom.ext
    intro r
    change u (productMap (Subalgebra.inclusion a) (Subalgebra.inclusion d)
      (includeLeft (S := K) (algebraMap R T r))) = w r
    rw [product_left,included_coord,he]
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers c)
    apply RingHom.ext
    intro r
    change u (productMap (Subalgebra.inclusion a) (Subalgebra.inclusion d)
      (includeRight (algebraMap R B r))) = v (includeRight (algebraMap R B r))
    rw [product_right,included_coord,he]
    exact h r

theorem diagonal_criterion (b c : R) [IsLocalization.Away b T] [IsLocalization.Away c B]
    [IsScalarTower K R T] [∀ p : PrimeSpectrum R, IsLocalRing (Base.rings K R E p)]
    (a : T ≤ Base.rings K R E p) (d : B ≤ Base.rings K R E p)
    (q : PrimeSpectrum (T ⊗[K] B))
    (h : ∀ r : R, includeLeft (S := K) (algebraMap R T r) - includeRight (algebraMap R B r)
      ∈ q.asIdeal)
    (hu : ∀ r : R, includeLeft (S := K) (algebraMap R T r) ∈ q.asIdeal ↔ r ∈ p.asIdeal) :
    q = Affine.diagonalPoint a d := by
  obtain ⟨L,_,_,v,hv⟩ := residue_test K q
  have he (r : R) := (hv _).mpr (h r)
  simp only [map_sub,sub_eq_zero] at he
  obtain ⟨u,hl,hw⟩ := factor_residue b c a d v he
    (fun r => isUnit_iff_ne_zero.trans (not_congr ((hv _).trans (hu r))))
  apply PrimeSpectrum.ext
  ext z
  change z ∈ q.asIdeal ↔ productMap (Subalgebra.inclusion a) (Subalgebra.inclusion d) z ∈
    IsLocalRing.maximalIdeal (Base.rings K R E p)
  rw [←hv,←hw,AlgHom.comp_apply,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    ←isUnit_map_iff u,isUnit_iff_ne_zero,not_not]

#print axioms factor_residue
#print axioms diagonal_criterion

end
end QuotAtlas
