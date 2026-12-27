import PhaseTwo.ManuscriptOrbitTranslationPreimage
import PhaseTwo.ManuscriptTransferConductor

/-!
# A conductor element from the fiber at a rational point

When the vertical test points of a finite composite agree with those of
the faithfully flat factor, the remaining finite map has a one-dimensional
fiber. Nakayama gives a conductor element of value one at the vertex.
-/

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

open CharTwo.OrbitOpen _root_.PhaseTwo.ManuscriptTransfer

variable {i : C →ₐ[K] B} {j : B →ₐ[K] A}

theorem fiber_scalar (hj : Fppf j.toRingHom) (x : A →ₐ[K] K)
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] (p : A →ₐ[K] S),
      p.comp (j.comp i) = ((Algebra.ofId K S).comp x).comp (j.comp i) →
        p.comp j = ((Algebra.ofId K S).comp x).comp j)
    (a : B) : ∃ b : C, a - i b ∈ Ideal.map i.toRingHom (RingHom.ker (x.comp (j.comp i))) := by
  let y := x.comp (j.comp i)
  let I := Ideal.map i.toRingHom (RingHom.ker y)
  let u := Ideal.Quotient.mkₐ K I
  have hu (c : C) : u (i c) = algebraMap K (B ⧸ I) (y c) := by
    rw [← u.commutes,← i.commutes]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    apply Ideal.mem_map_of_mem
    change y (c - algebraMap K C (y c)) = 0
    rw [map_sub,y.commutes,Algebra.algebraMap_self_apply,sub_self]
  obtain ⟨S,_,_,e,p,he,hp⟩ := fppf_square hj u
  have hq := h p (by
    apply AlgHom.ext
    intro c
    change p (j (i c)) = algebraMap K S (y c)
    exact (DFunLike.congr_fun hp.square.symm (i c)).trans
      ((congrArg e (hu c)).trans (e.commutes _)))
  refine ⟨algebraMap K C (x (j a)),?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change u (a - i (algebraMap K C (x (j a)))) = 0
  rw [map_sub,i.commutes,u.commutes,sub_eq_zero]
  apply he.injective
  exact (DFunLike.congr_fun hp.square a).trans
    ((DFunLike.congr_fun hq a).trans (e.commutes _).symm)

theorem fiber_conductor (hi : i.toRingHom.Finite) (hj : Fppf j.toRingHom) (x : A →ₐ[K] K)
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] (p : A →ₐ[K] S),
      p.comp (j.comp i) = ((Algebra.ofId K S).comp x).comp (j.comp i) →
        p.comp j = ((Algebra.ofId K S).comp x).comp j) :
    ∃ c ∈ conductorIdeal i, x (j (i c)) = 1 := by
  let := i.toAlgebra
  let : Module.Finite C B := hi
  let y := x.comp (j.comp i)
  have hle : (⊤ : Submodule C B) ≤ LinearMap.range (Algebra.linearMap C B) ⊔
      (RingHom.ker y) • (⊤ : Submodule C B) := by
    intro a _
    obtain ⟨b,hb⟩ := fiber_scalar hj x h a
    rw [Ideal.smul_top_eq_map]
    exact Submodule.mem_sup.mpr ⟨i b,⟨b,rfl⟩,a-i b,hb,add_sub_cancel _ _⟩
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl hle
  have h₁ : y (r-1) = 0 := hr
  rw [map_sub,map_one,sub_eq_zero] at h₁
  exact ⟨r,fun a => hr' (Submodule.smul_mem_pointwise_smul a r ⊤ Submodule.mem_top),h₁⟩

end PhaseTwo.ManuscriptOrbit.Translation
