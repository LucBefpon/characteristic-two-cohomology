import PhaseTwo.HeightKernelSpace
import PhaseTwo.HeightGradedQuotient

/-! # Scalar extension of filtered images and restriction kernels -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open scoped TensorProduct
variable {E R S : Type} [Field E] [Algebra K E]
    [CommRing R] [Algebra E R] [CommRing S] [Algebra E S]
    {j : C →+* R} {k : D →+* S} {p : C →ₐ[K] D} {q : R →ₐ[E] S}
    (h : Scalar.Extends K E j) (t : Scalar.Extends K E k) (hp : ∀ x, q (j x) = k (p x))


theorem extend_inter (P Q : Submodule K C) :
    extendSpace h (P ⊓ Q) = extendSpace h P ⊓ extendSpace h Q := by
  ext x
  simp only [Submodule.mem_inf,mem_extendSpace,forall_and]

include hp in
theorem extend_image (P : Submodule K C) :
    extendSpace t (P.map p.toLinearMap) = (extendSpace h P).map q.toLinearMap := by
  refine le_antisymm ((extend_le t _ _).mpr ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨j x,(mem_ground_extend h P x).mpr hx,hp x⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (mem_extendSpace t _ _).mpr fun b => ⟨h.part b x,(mem_extendSpace h P x).mp hx b,
    HeightGraded.part_linear h t p.toLinearMap q.toLinearMap hp b x⟩

include t hp in
theorem extend_kernel :
    extendSpace h (LinearMap.ker p.toLinearMap) = LinearMap.ker q.toLinearMap := by
  refine le_antisymm ((extend_le h _ _).mpr ?_) ?_
  · intro x hx
    change q (j x) = 0
    rw [hp,show p x = 0 from hx,map_zero]
  intro x hx
  rw [mem_extendSpace]
  intro b
  rw [LinearMap.mem_ker,HeightGraded.part_linear h t p.toLinearMap q.toLinearMap hp,
    LinearMap.mem_ker.mp hx,map_zero]

theorem along_scalar {W : (G.extendField E).AlgebraAction R}
    (he : ∀ x, W.ρ (j x) = h.coactionMap B (X.ρ x)) (ι : L.Hom G) (x : C) :
    (W.alongHom (ι.scalarExtension E)).ρ (j x) =
      h.coactionMap A ((X.alongHom ι).ρ x) := by
  change Algebra.TensorProduct.map (AlgHom.id E R) (ι.scalarExtension E).pull (W.ρ (j x)) =
    h.coactionMap A (Algebra.TensorProduct.map (AlgHom.id K C) ι.pull (X.ρ x))
  rw [he]
  generalize X.ρ x = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul c b => rw [Scalar.Extends.coactionMap_tmul,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul,Scalar.Extends.coactionMap_tmul]; rfl


end
end PhaseTwo.HeightKernel
