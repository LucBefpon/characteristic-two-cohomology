import PhaseTwo.ManuscriptOrbitTranslationBuild

/-! # Faithful flatness from the dual families -/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


variable {j : D.Hom Y} {L : Subalgebra K A} {φ : A →ₐ[K] L} {f : C →ₐ[K] L}
open CharTwo.OrbitOpen

theorem dual_flat {P Q I : Type} [CommRing P] [CommRing Q] [Algebra P Q] [Fintype I]
    (p : Q →ₗ[P] P) (u v : I → Q)
    (h : ∀ a : Q, ∑ i, p (u i * a) • v i = a) : OrbitOpen.Flat P Q := by
  intro M N _ _ _ _ f hf x y hxy
  let d := fun i => p.comp (LinearMap.mul P Q (u i))
  have he (t : Q ⊗[P] M) : ∑ i, v i ⊗ₜ[P] coeff (d i) t = t := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,ha,hb]
    | tmul a b =>
      conv_rhs => lhs; rw [← h a]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [coeff_tmul,TensorProduct.smul_tmul]
        rfl
  rw [← he x,← he y]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun a => v i ⊗ₜ[P] a) (hf ?_)
  rw [coeff_natural,coeff_natural,hxy]

theorem Diagram.fppf [IsNoetherianRing C] (h : Diagram j z L φ f)
    (hi : Function.Injective f) (hu : h.μ 1 = 1) :
    f.toRingHom.Finite ∧ Fppf f.toRingHom := by
  let := f.toAlgebra
  let p : L →ₗ[C] C := {
    toFun := h.p
    map_add' a b := by
      apply hi
      apply Subtype.ext
      rw [map_add,Subalgebra.coe_add,h.projection,h.projection,h.projection,
        Subalgebra.coe_add,map_add]
    map_smul' c a := by
      apply hi
      apply Subtype.ext
      change (f (h.p (c • a))).val = (f (c * h.p a)).val
      rw [h.projection,map_mul,Subalgebra.coe_mul,h.projection,Algebra.smul_def]
      change project j h.μ ((f c).val * a.val) = _
      rw [mul_comm,project_mul _ _ _ (h.fixed c),mul_comm] }
  have hp : p 1 = 1 := by
    apply hi
    apply Subtype.ext
    change (f (h.p 1)).val = (f 1).val
    rw [h.projection,map_one]
    exact project_fixed j h.μ hu (by intro R _ _ g d; rw [Subalgebra.coe_one,map_one,map_one])
  obtain ⟨I,fi,u,b,hd⟩ := h.dual
  have hs (a : L) : ∑ i, p (u i * a) • φ (b i) = a := hd a
  have hm : Module.Finite C L := (finite_projective p u (φ ∘ b) hs).1
  have hm' : f.toRingHom.Finite := hm
  exact ⟨hm',⟨⟨dual_flat p u (φ ∘ b) hs,pure_of_split p hp⟩,
    RingHom.FinitePresentation.of_finiteType.mp hm'.finiteType⟩⟩

end PhaseTwo.ManuscriptOrbit.Translation
