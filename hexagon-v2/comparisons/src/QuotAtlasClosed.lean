import QuotAtlasPaired
import CharTwo.CentralImages

/-!
The actual restriction M_V → M_Z and the corresponding locally closed
image of the quotient. A model is the release presentation of the
ordinary orbit closure. Full is a lower bound inside K[G].
-/
namespace QuotAtlas
open PrimeSpectrum CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.OrbitOpen PhaseTwo.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {y : B →ₐ[K] K} {z : C →ₐ[K] K} {π : B →ₐ[K] C} {U : Set C}

theorem preimage_locus (hp : Function.Surjective π) :
    comap π.toRingHom ⁻¹' locus (π ⁻¹' U) = locus U := by
  ext q
  change comap π.toRingHom q ∈ zariski (π ⁻¹' U) ↔ q ∈ zariski U
  rw [mem_zariski,mem_zariski]
  constructor
  · rintro ⟨a,h,h'⟩
    exact ⟨π a,h,h'⟩
  rintro ⟨b,h,h'⟩
  obtain ⟨a,rfl⟩ := hp b
  exact ⟨a,h,h'⟩

theorem locally_closed_image (hp : Function.Surjective π) :
    comap π.toRingHom '' locus U =
      zeroLocus (RingHom.ker π.toRingHom) ∩ locus (π ⁻¹' U) := by
  have hi : Set.range (comap π.toRingHom) = zeroLocus (RingHom.ker π.toRingHom) :=
    range_comap_of_surjective _ _ hp
  rw [←hi,←preimage_locus (U := U) hp,Set.image_preimage_eq_inter_range,Set.inter_comm]

variable [CharP K 2]

def firstMap (he : X.Equivariant Y π) : X.firstInvariants →ₐ[K] Y.firstInvariants :=
  (π.comp X.firstInvariants.val).codRestrict _ (fun x => he.on_first x.property)

def restrictionM (he : X.Equivariant Y π) :
    Untwist K X.firstInvariants →ₐ[K] Untwist K Y.firstInvariants :=
  Untwist.extend (firstMap he)

theorem restrict_value (he : X.Equivariant Y π) (a : Untwist K X.firstInvariants) :
    (restrictionM he a).val.val = π a.val.val := rfl

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem map_untwist {T : Type} [CommRing T] [Algebra K T] {Z : G.AlgebraAction T}
    (s : G.Smooth) {k : T →ₐ[K] X.firstInvariants}
    (hf : Representation.FactorsFrobenius Z.rep)
    (hk : Z.Equivariant X (X.firstInvariants.val.comp k)) :
    (Z.untwist s hf).Equivariant (firstUntwist X s) (Untwist.extend k) := by
  apply AlgebraAction.equivariant_of_points (G.separating_of_smooth s)
  intro g a
  unfold firstUntwist
  rw [untwist_act,untwist_act]
  apply (Untwist.of K _).symm.injective
  apply Subtype.ext
  change X.firstInvariants.val ((firstAction X s).act g (k a.val)) =
    X.firstInvariants.val (k (Z.act g a.val))
  rw [← Equivariant.on_act (first_equivariant X s)]
  exact hk.on_act g a.val

theorem restrictionM_equivariant (s : G.Smooth) (he : X.Equivariant Y π) :
    (firstUntwist X s).Equivariant (firstUntwist Y s) (restrictionM he) := by
  apply map_untwist s (first_factors X s)
  apply AlgebraAction.equivariant_of_points (G.separating_of_smooth s)
  intro g a
  change Y.act g (π a.val) = π (X.firstInvariants.val ((firstAction X s).act g a))
  rw [he.on_act,←Equivariant.on_act (first_equivariant X s)]
  rfl

theorem restrictionM_surj (s : G.Smooth) (m : Model X y Y z π) (hf : Full X y) :
    Function.Surjective (restrictionM m.equiv) := by
  intro a
  obtain ⟨b,hb,he⟩ := m.lifts s hf a.val.val a.val.property
  exact ⟨Untwist.of K _ ⟨b,hb⟩,congrArg (Untwist.of K _) (Subtype.ext he)⟩

theorem restrictionM_pull (red : G.Reductive) (m : Model X y Y z π) :
    (firstRoot red Y z).comp (restrictionM m.equiv) = firstRoot red X y := by
  let := red.domain
  let := G.coordinate_char
  apply AlgHom.ext
  intro a
  apply frobenius_inj A 2
  change (firstRoot red Y z (restrictionM m.equiv a))^2 = (firstRoot red X y a)^2
  rw [firstRoot,firstRoot,orbitRoot_sq,orbitRoot_sq]
  exact compare_pull (G.separating_of_smooth red.smooth) m.equiv m.base a.val.val

theorem restrictionM_closed (red : G.Reductive) (m : Model X y Y z π) (hf : Full X y) :
    let q := restrictionM m.equiv
    let W := locus (charts (firstRoot red Y z))
    X.lieInvariants.map π = Y.lieInvariants ∧
    Function.Surjective q ∧ (firstUntwist X red.smooth).Equivariant (firstUntwist Y red.smooth) q ∧
    (firstRoot red Y z).comp q = firstRoot red X y ∧
    Topology.IsClosedEmbedding (comap q.toRingHom) ∧
    Set.range (comap q.toRingHom) = zeroLocus (RingHom.ker q.toRingHom) ∧
    comap q.toRingHom '' W = zeroLocus (RingHom.ker q.toRingHom) ∩
      locus (q ⁻¹' charts (firstRoot red Y z)) := by
  have hs := restrictionM_surj red.smooth m hf
  exact ⟨m.lie_restriction red.smooth hf,hs,restrictionM_equivariant red.smooth m.equiv,
    restrictionM_pull red m,isClosedEmbedding_comap_of_surjective _ _ hs,
    range_comap_of_surjective _ _ hs,locally_closed_image hs⟩

#print axioms restrictionM_pull
#print axioms restrictionM_closed

end
end QuotAtlas
