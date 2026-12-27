import PhaseTwo.ABDegreeCompatible

/-! # Transport of projectors along isomorphisms -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AffineGroup.Flag
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K]  [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


variable {N : Type} [AddCommGroup N] [Module K N] {W : L.Representation N}

def conjugate (p : M ≃ₗ[K] N) (e : M →ₗ[K] M) : N →ₗ[K] N :=
  (p.toLinearMap.comp e).comp p.symm.toLinearMap

theorem conjugate_apply (p : M ≃ₗ[K] N) (e : M →ₗ[K] M) (x : M) :
    conjugate p e (p x) = p (e x) := by
  change p (e (p.symm (p x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem Retracts.conjugate_top {e : M →ₗ[K] M} (r : Retracts V e S ⊤)
    (p : M ≃ₗ[K] N) (h : ∀ g x, W.onPoints g (p x) = p (V.onPoints g x)) :
    Retracts W (conjugate p e) (S.map p.toLinearMap) ⊤ := by
  have hm (x : N) : conjugate p e x ∈ S.map p.toLinearMap := by
    obtain ⟨y,rfl⟩ := p.surjective x
    exact ⟨e y,r.mem y trivial,(conjugate_apply p e y).symm⟩
  have hf : ∀ x ∈ S.map p.toLinearMap, conjugate p e x = x := by
    rintro _ ⟨y,hy,rfl⟩
    exact (conjugate_apply p e y).trans (congrArg p (r.fixes y hy))
  refine ⟨le_top,fun x _ => hm x,hf,fun x => hf _ (hm x),fun g x => ?_⟩
  obtain ⟨y,rfl⟩ := p.surjective x
  rw [h,conjugate_apply,conjugate_apply,r.act,h]

theorem finite_image (f : M →ₗ[K] N) (S : Submodule K M)
    [Module.Finite K S] : Module.Finite K (S.map f) := by
  let q : S →ₗ[K] S.map f :=
    (f.domRestrict S).codRestrict _ fun x => ⟨x.val,x.property,rfl⟩
  apply Module.Finite.of_surjective q
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩


end
end PhaseTwo.ABDegree
