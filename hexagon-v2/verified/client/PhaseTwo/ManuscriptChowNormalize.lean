import PhaseTwo.ManuscriptChowCut
import PhaseTwo.ABDimensionTensor

/-!
# Finite normalizing coordinates on the scalar extension
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open AffineGroup
variable {k : Type} [Field k] [Algebra k A] [Algebra k F] {G : AffineGroup k A}

open MvPolynomial CharTwo.Local

theorem viaPoly {ι : Type} [Fintype ι] {R : Type} [CommRing R] [Algebra F R]
    (j : F ⊗[k] MvPolynomial ι k →ₐ[F] R)
    (hij : Function.Injective j) (hfj : j.toRingHom.Finite) : Normalization F R := by
  let e := (algebraTensorAlgEquiv k F (σ := ι)).symm
  exact ⟨ι, inferInstance, j.comp e.toAlgHom, hij.comp e.injective,
    hfj.comp e.toRingEquiv.finite⟩

theorem viaExtension {ι : Type} [Fintype ι]
    (g : MvPolynomial ι k →ₐ[k] A) (hi : Function.Injective g)
    (hf : g.toRingHom.Finite) : Normalization F (F ⊗[k] A) := by
  let e := AlgHom.id k F
  let t := Algebra.TensorProduct.map e g
  have hij : Function.Injective (Algebra.TensorProduct.map e g) :=
    PGL2.tensor_injective Function.injective_id hi
  have hfj : (Algebra.TensorProduct.map e g).toRingHom.Finite :=
    RingHom.Finite.tensorProductMap (f := e) (g := g) (RingEquiv.refl F).finite hf
  let j : F ⊗[k] MvPolynomial ι k →ₐ[F] F ⊗[k] A :=
    { toRingHom := t.toRingHom
      commutes' := by
        intro r
        change t (r ⊗ₜ[k] 1) = r ⊗ₜ[k] 1
        unfold t
        rw [Algebra.TensorProduct.map_tmul,map_one]
        rfl }
  exact viaPoly j hij hfj

theorem normalization (F : Type) [Field F] [Algebra k F] [IsAlgClosed k]
    [Nontrivial A] [h : Algebra.FiniteType k A] :
    Normalization F (F ⊗[k] A) := by
  obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  rw [aeval_unique f] at hf
  obtain ⟨ι,_,w,_,hi,hfin⟩ :=
    Vertex.Normalize.normalize (f ∘ X) (⊤ : Submodule k A) (fun _ => trivial) hf
  exact viaExtension (F := F) (aeval w) hi hfin

end
end PhaseTwo.ManuscriptChow
