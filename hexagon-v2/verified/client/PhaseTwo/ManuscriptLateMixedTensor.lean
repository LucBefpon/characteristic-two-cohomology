import PhaseTwo.ManuscriptLateBlocksReduced
import PhaseTwo.ManuscriptLateMixedProjection

/-! # Corollary 12.5, normality of the tensor product of cone algebras -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

theorem tensor_injection (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Algebra.TensorProduct.map f g) := by
  obtain ⟨p,hp⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨q,hq⟩ := g.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  exact (sections f g p q (fun a => LinearMap.congr_fun hp a)
    (fun b => LinearMap.congr_fun hq b)).injective

theorem tensor [IsDomain A] [IsDomain B] [IsDomain R] [IsDomain S]
    [IsDomain (A ⊗[K] B)] [IsDomain (B ⊗[K] A)]
    [IsIntegrallyClosed R] [IsIntegrallyClosed S] [IsIntegrallyClosed (A ⊗[K] B)]
    (sep : G.separating) (sep' : H.separating)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsIntegrallyClosed (R ⊗[K] S) := by
  let i := Algebra.TensorProduct.map f g
  have hi : Function.Injective i := tensor_injection hf hg
  let := Function.Injective.isDomain _ hi
  obtain ⟨p,hp⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨q,hq⟩ := g.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  apply normal_of_relative i.toRingHom hi
  intro z hz a b hb he
  have hb' : i b ≠ 0 := (map_ne_zero_iff i hi).mpr hb
  refine ⟨TensorProduct.map p q z,?_⟩
  exact (joint f g p q z).trans (by
    rw [right_fixed sep hg q (fun b => LinearMap.congr_fun hq b) hz hb' he,
      fixed sep' hf p (fun a => LinearMap.congr_fun hp a) hz hb' he])

attribute [local instance] tensor_finiteType

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem cone_tensor (red : G.Reductive) (rh : H.Reductive)
    (hx : IsIntegrallyClosed G.Cone) (hy : IsIntegrallyClosed H.Cone) :
    IsIntegrallyClosed (G.Cone ⊗[K] H.Cone) := by
  obtain ⟨_,hp,_⟩ := reference_line red
  obtain ⟨_,hq,_⟩ := reference_line rh
  let := red.domain
  let := rh.domain
  let := (paired_domains red).1
  let := (paired_domains rh).1
  let := (Blocks.reductive red rh).domain
  let := (Blocks.reductive rh red).domain
  let := (Blocks.reductive red rh).normal
  exact tensor (G.separating_of_smooth red.smooth) (H.separating_of_smooth rh.smooth) hp hq

end
end PhaseTwo.ManuscriptLate.Mixed
