import FrobBridgeAffineKernel

/-! A surjection of integral coordinate rings gives a topological closed
embedding, surjective maps on the actual stalks, and the reduced kernel. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas Space
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (E Q : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E] [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q]
    [IsFractionRing S Q] {p : R →ₐ[K] S} (hp : Function.Surjective p)

include hp in
theorem coord_surjective {x : PrimeSpectrum S} {y : PrimeSpectrum R}
    (hy : y = comap p.toRingHom x) (u : Base.rings K R E y →+* Base.rings K S Q x)
    (h : ∀ r, u (Sections.coord K E y r) = Sections.coord K Q x (p r)) :
    Function.Surjective u := by
  intro z
  obtain ⟨b,a,hb,he⟩ := (Base.mem_iff K x _).mp z.property
  obtain ⟨r,rfl⟩ := hp b
  obtain ⟨s,rfl⟩ := hp a
  have hr : r ∉ y.asIdeal := by rw [hy]; exact hb
  have hu := (coord_unit_iff (K := K) (E := E) y r).mpr hr
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  refine ⟨v * Sections.coord K E y s, (hu.map u).mul_right_inj.mp ?_⟩
  rw [←map_mul,←mul_assoc,hv,one_mul,h,h,mul_comm]
  exact Subtype.ext he.symm

variable [CharP K 2]

theorem spectrumMap_stalk (p : R →ₐ[K] S) (x : PrimeSpectrum S) (r : R) :
    stalkMap (spectrumMap E Q p) x
      (Sections.coord K E ((spectrumMap E Q p).pt x) r) =
      Sections.coord K Q x (p r) := by
  have he := stalkMap_germ (spectrumMap E Q p) x (U := ⊤) trivial
    (baseOn (Base.regular K R E) le_rfl r)
  exact he.trans (congrArg ((spectrum K S Q).germ (U := ⊤) (x := x) trivial)
    (spectrumMap_app E Q p r))

include hp in
theorem spectrumMap_closed : Topology.IsClosedEmbedding (spectrumMap E Q p).pt := by
  rw [spectrumMap_pt]
  exact isClosedEmbedding_comap_of_surjective _ _ hp

include hp in
theorem spectrumMap_surjective (x : PrimeSpectrum S) :
    Function.Surjective (stalkMap (spectrumMap E Q p) x) :=
  coord_surjective E Q hp (congrFun (spectrumMap_pt E Q p) x) _ (spectrumMap_stalk E Q p x)

include hp in
theorem spectrumMap_lifts : LocalLift (spectrumMap E Q p) :=
  lift_of_surjective (spectrumMap_closed E Q hp).isInducing (spectrumMap_surjective E Q hp)

include hp in
theorem spectrumMap_zeroLocus [IsDomain S] (U : Opens (spectrum K R E).pts) :
    RingHom.ker ((spectrumMap E Q p).app U) =
      (spectrum K R E).ideal (zeroLocus (RingHom.ker p.toRingHom)) U := by
  exact (spectrumMap_kernel p U).trans (congrArg (fun Z : Set (PrimeSpectrum R) =>
    (spectrum K R E).ideal Z U) (range_comap_of_surjective _ _ hp))

#print axioms spectrumMap_stalk
#print axioms spectrumMap_closed
#print axioms spectrumMap_surjective
#print axioms spectrumMap_lifts
#print axioms spectrumMap_zeroLocus

end
end FrobBridge
