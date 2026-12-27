import PhaseTwo.HeightKernelLayer

/-! # Induced sections that survive at a given height -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}

namespace LayerMap
variable (u : LayerMap d V S m Z)

def image (P : Submodule K M) : Submodule K N := (P ⊓ d.W V m).map u.p

theorem le (h : P ≤ Q) : u.image P ≤ u.image Q := Submodule.map_mono (inf_le_inf_right _ h)

theorem stable (hq : Q ≤ S) (hs : Weights.Stable V.onPoints Q) :
    Weights.Stable Z.onPoints (u.image Q) := by
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨_,⟨hs g _ hx.1,(d.split V).level_stable _ g _ hx.2⟩,u.act g x ⟨hq hx.1,hx.2⟩⟩

def project (Q : Submodule K M) : ↥(Q ⊓ d.W V m) →ₗ[K] u.image Q :=
  (u.p.comp (Q ⊓ d.W V m).subtype).codRestrict _ fun x => ⟨_,x.property,rfl⟩

theorem project_onto (Q : Submodule K M) : Function.Surjective (u.project Q) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem keep (cell : BigCell d.weights) (con : d.ContractsBoth) (hq : Q ≤ S)
    (h : Series d V ⊥ P) (s : Section d V P Q μ) (hm : d.height μ = m) :
    Nonempty (Section d Z (u.image P) (u.image Q) μ) := by
  let I := Q ⊓ d.W V m
  let r := Submodule.inclusion (show I ≤ Q from inf_le_left)
  have hk : LinearMap.ker (u.project Q) ≤ LinearMap.ker (s.q.comp r) := by
    intro x hx
    have hh : u.p x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have ht := (u.vanishes _ ⟨hq x.property.1,x.property.2⟩).mp hh
    exact LinearMap.mem_ker.mpr ((s.ker (r x)).mpr
      (section_zero s (show m - 1 < d.height μ by omega) x.property.1 ht))
  let q := LinearMap.liftOfSurjective (u.project_onto Q) ⟨s.q.comp r,hk⟩
  have hf (x : I) : q (u.project Q x) = s.q (r x) :=
    LinearMap.equivOfSurjective_apply (u.project_onto Q) hk
  refine ⟨⟨u.le s.le,u.stable hq s.stable,s.dominant,q,?_,?_,?_⟩⟩
  · intro y
    obtain ⟨x,rfl⟩ := s.onto y
    obtain ⟨z,hz,ht⟩ := section_lift cell con h s hm.le x.property
    let w : I := ⟨_,Q.sub_mem x.property (s.le hz),ht⟩
    refine ⟨u.project Q w,(hf w).trans ?_⟩
    change s.q (x - (⟨z,s.le hz⟩ : Q)) = s.q x
    rw [map_sub,(s.ker ⟨z,s.le hz⟩).mpr hz,sub_zero]
  · intro y
    obtain ⟨x,rfl⟩ := u.project_onto Q y
    rw [hf,s.ker]
    refine ⟨fun hx => ⟨_,⟨hx,x.property.2⟩,rfl⟩,?_⟩
    rintro ⟨z,hz,hz'⟩
    let w : I := ⟨z,s.le hz.1,hz.2⟩
    have e : u.project Q w = u.project Q x := Subtype.ext hz'
    rw [← s.ker,← hf,← e,hf]
    exact (s.ker _).mpr hz.1
  intro g y
  obtain ⟨x,rfl⟩ := u.project_onto Q y
  let w : I := ⟨_,s.stable g _ x.property.1,(d.split V).level_stable _ g _ x.property.2⟩
  have e : (⟨_,u.stable hq s.stable g _ (u.project Q x).property⟩ : u.image Q) = u.project Q w :=
    Subtype.ext (u.act g _ ⟨hq x.property.1,x.property.2⟩).symm
  rw [hf,e,hf]
  exact s.act g (r x)
end LayerMap


end
end PhaseTwo.HeightKernel
