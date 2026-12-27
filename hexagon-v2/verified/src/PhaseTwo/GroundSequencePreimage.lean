import PhaseTwo.GroundFiltrationGood

/-! # A filtration factor pulled back from the image -/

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


def above (f : M →ₗ[K] D) (T : Submodule K M) (S : Submodule K D) : Submodule K M :=
  T ⊓ S.comap f

omit [CharP K 2] in
theorem above_image (h : P' ≤ T.map f) : (above f T P').map f = P' := by
  refine le_antisymm ?_ (fun x hx => ?_)
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  obtain ⟨y,hy,rfl⟩ := h hx
  exact ⟨y,⟨hy,hx⟩,rfl⟩

omit [CharP K 2] in
theorem above_ker (f : M →ₗ[K] D) (T : Submodule K M) (P' : Submodule K D) :
    LinearMap.ker f ⊓ above f T P' = LinearMap.ker f ⊓ T := by
  refine le_antisymm (fun _ hx => ⟨hx.1,hx.2.1⟩) (fun x hx => ⟨hx.1,hx.2,?_⟩)
  change f x ∈ P'
  rw [LinearMap.mem_ker.mp hx.1]
  exact P'.zero_mem

theorem above_stable (hf : V.Intertwines W f) (ht : V.CoeffStable T)
    (hs : W.CoeffStable P') : V.CoeffStable (above f T P') := by
  intro u x hx
  refine ⟨ht u _ hx.1,?_⟩
  change f (V.action u x) ∈ P'
  rw [← (Bar.FiniteGroup.intertwines_all _ _ _).mp hf]
  exact hs u _ hx.2

def factor_above (hf : V.Intertwines W f) (ht : V.CoeffStable T) (h : Q' ≤ T.map f)
    (s : Factor d W P' Q' μ) : Factor d V (above f T P') (above f T Q') μ where
  le := inf_le_inf_left _ (Submodule.comap_mono s.le)
  stable := above_stable hf ht s.stable
  dominant := s.dominant
  q := s.q.comp (levelOut (above_image h))
  onto := s.onto.comp (levelOut_onto (above_image h))
  ker x := (s.ker _).trans ⟨fun hx => ⟨x.property.1,hx⟩,fun hx => hx.2⟩
  act u x := by
    refine Eq.trans ?_ (s.act u (levelOut (above_image h) x))
    exact congrArg (fun z : Q' => (s.q z).val)
      (Subtype.ext ((Bar.FiniteGroup.intertwines_all _ _ _).mp hf u x.val).symm)
end
end PhaseTwo.GroundSequence
