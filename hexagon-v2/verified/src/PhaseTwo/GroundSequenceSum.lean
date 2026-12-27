import PhaseTwo.GroundFiltrationAppend
import PhaseTwo.GroundFiltrationCoordinates

/-! # A filtration factor on a sum with nonzero intersection -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [Infinite L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundFiltration HeightKernel GroundSection
variable {P Q T S : Submodule K M} {μ : F.P} {D : Type} [AddCommGroup D] [Module K D]
    {W : G.frobeniusTwist.Representation D} {f : M →ₗ[K] D} {P' Q' : Submodule K D}


omit [CharP K 2] in
theorem extend_vanishing (q : Q →ₗ[K] D) (h : ∀ x : Q, x.val ∈ T → q x = 0) :
    ∃ g : M →ₗ[K] D, (∀ x ∈ T, g x = 0) ∧ ∀ x : Q, g x.val = q x := by
  let p := T.mkQ.comp Q.subtype
  have hk : LinearMap.ker p.rangeRestrict ≤ LinearMap.ker q := by
    intro x hx
    have hp : p x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    exact LinearMap.mem_ker.mpr (h x ((Submodule.Quotient.mk_eq_zero T).mp hp))
  have ho : Function.Surjective p.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let t := LinearMap.liftOfSurjective ho ⟨q,hk⟩
  refine ⟨(t.comp (GroundFiltration.retract p.range)).comp T.mkQ,fun x hx => ?_,fun x => ?_⟩
  · rw [LinearMap.comp_apply,show T.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero T).mpr hx,
      map_zero]
  change t (GroundFiltration.retract p.range (p.rangeRestrict x).val) = _
  rw [retract_val]
  exact LinearMap.equivOfSurjective_apply ho hk

theorem factor_sum (s : Factor d V P Q μ) (ht : V.CoeffStable T) (hi : T ⊓ Q ≤ P) :
    Nonempty (Factor d V (T ⊔ P) (T ⊔ Q) μ) := by
  obtain ⟨g,hg,he⟩ := extend_vanishing s.q
    (show ∀ x : Q, x.val ∈ T → s.q x = 0 from fun x hx =>
      (s.ker x).mpr (hi ⟨hx,x.property⟩))
  refine ⟨⟨sup_le_sup_left s.le _,stable_sup ht s.stable,s.dominant,
    g.comp (T ⊔ Q : Submodule K M).subtype,?_,?_,?_⟩⟩
  · intro y
    obtain ⟨x,rfl⟩ := s.onto y
    exact ⟨⟨x.val,(le_sup_right : Q ≤ T ⊔ Q) x.property⟩,he x⟩
  · intro x
    change g x.val = 0 ↔ x.val ∈ T ⊔ P
    constructor
    · intro h
      obtain ⟨t,hy,z,hz,hx⟩ := Submodule.mem_sup.mp x.property
      rw [← hx,map_add,hg _ hy,zero_add,he ⟨z,hz⟩] at h
      exact Submodule.mem_sup.mpr ⟨_,hy,_,(s.ker _).mp h,hx⟩
    intro h
    obtain ⟨t,hy,z,hz,hx⟩ := Submodule.mem_sup.mp h
    rw [← hx,map_add,hg _ hy,zero_add,he ⟨z,s.le hz⟩]
    exact (s.ker _).mpr hz
  intro u x
  change (g (V.action u x.val)).val = G.frobeniusTwist.leftRegular.rep.action u (g x.val).val
  obtain ⟨t,hy,z,hz,hx⟩ := Submodule.mem_sup.mp x.property
  rw [← hx,map_add,map_add,hg _ (ht u _ hy),zero_add,map_add,hg _ hy,zero_add,
    he ⟨z,hz⟩,he ⟨_,s.stable u _ hz⟩]
  exact s.act u ⟨z,hz⟩
end
end PhaseTwo.GroundSequence
