import PhaseTwo.ManuscriptOrbitTranslationDual

/-!
# The finite projective map of ordinary normalized orbit rings

For any central isogeny and any pair of representatives related by
projection, the natural inclusion is split and finite projective.
The splitting and a dual family come from the same averaging functional
on the preimage of the full scheme centralizer.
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

/-- Finite dual families exhibit the module as a summand of finite free. -/
theorem finite_projective {P Q I : Type} [CommRing P] [CommRing Q] [Algebra P Q] [Fintype I]
    (p : Q →ₗ[P] P) (u v : I → Q)
    (h : ∀ a : Q, ∑ i, p (u i * a) • v i = a) :
    Module.Finite P Q ∧ Module.Projective P Q := by
  let j : Q →ₗ[P] I → P := LinearMap.pi fun i => p.comp (LinearMap.mul P Q (u i))
  let q : (I → P) →ₗ[P] Q := ∑ i, (LinearMap.proj i).smulRight (v i)
  have he (a : Q) : q (j a) = a := by
    rw [show q = _ from rfl,LinearMap.sum_apply]
    exact h a
  exact ⟨Module.Finite.of_surjective q (fun a => ⟨j a,he a⟩),
    Module.Projective.of_split j q (LinearMap.ext he)⟩

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K C]

theorem descended (red : G.Reductive) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (x : Null G) (y : Null Y) (he : π.point (expPoint redY y).val = (expPoint red x).val)
    (m : Average (fiber red π x).scheme (shift (fiber red π x).incl (expPoint redY y).val)) :
    let f := inclusion red redY π x y he
    letI := f.toAlgebra
    ∃ p : orbit_normal redY y →ₗ[orbit_normal red x] orbit_normal red x,
      (∀ a, π.pull (p a).val = project (fiber red π x).incl m.μ a.val) ∧
      ∀ a, p (f a) = a := by
  intro f
  let := f.toAlgebra
  let j := (fiber red π x).incl
  have h := central_fiber red hπ x he
  have hf (b : orbit_normal red x) : Fixed j (π.pull b.val) :=
    (fixed_iff red hπ x _).mpr ⟨b,rfl⟩
  choose p hp using fun a : orbit_normal redY y =>
    (fixed_iff red hπ x _).mp (h.fixed m a.property)
  let q : orbit_normal redY y →ₗ[orbit_normal red x] orbit_normal red x := {
    toFun := p
    map_add' a b := by
      apply Subtype.ext
      apply hπ.pull_injective
      change π.pull (p (a+b)).val = π.pull ((p a).val + (p b).val)
      rw [map_add,hp,hp,hp,Subalgebra.coe_add,map_add]
    map_smul' b a := by
      apply Subtype.ext
      apply hπ.pull_injective
      change π.pull (p (b • a)).val = π.pull (b.val * (p a).val)
      rw [map_mul,hp,hp,Algebra.smul_def]
      change project j m.μ (π.pull b.val * a.val) = π.pull b.val * project j m.μ a.val
      rw [mul_comm,mul_comm (π.pull b.val),project_mul j _ _ (hf b)] }
  refine ⟨q,hp,fun b => Subtype.ext (hπ.pull_injective ?_)⟩
  change π.pull (p (f b)).val = π.pull b.val
  rw [hp]
  exact project_fixed j m.μ m.one (hf b)

theorem extension (red : G.Reductive) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (x : Null G) (y : Null Y) (he : π.point (expPoint redY y).val = (expPoint red x).val) :
    ∃ f : orbit_normal red x →ₐ[K] orbit_normal redY y,
      (∀ a, (f a).val = π.pull a.val) ∧
      letI := f.toAlgebra
      Module.Finite (orbit_normal red x) (orbit_normal redY y) ∧
      Module.Projective (orbit_normal red x) (orbit_normal redY y) ∧
      ∃ p : orbit_normal redY y →ₗ[orbit_normal red x] orbit_normal red x, ∀ a, p (f a) = a := by
  let f := inclusion red redY π x y he
  let := f.toAlgebra
  have h := central_fiber red hπ x he
  obtain ⟨m⟩ := h.average redY (expPoint redY y).property
  obtain ⟨p,hp,hp'⟩ := descended red redY hπ x y he m
  obtain ⟨I,fi,u,v,hd⟩ := h.dual m
  have ht (a : orbit_normal redY y) : ∑ i, p (u i * a) • v i = a := by
    apply Subtype.ext
    change (orbit_normal redY y).val (∑ i, p (u i * a) • v i) = a.val
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (hd a)
    rw [Algebra.smul_def]
    change π.pull (p (u i * a)).val * (v i).val = _
    rw [hp]
    rfl
  obtain ⟨hf,hq⟩ := finite_projective p u v ht
  exact ⟨f,fun _ => rfl,hf,hq,p,hp'⟩

end PhaseTwo.ManuscriptOrbit.Translation
