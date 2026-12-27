import PhaseTwo.RepDensity
import Extension.OrbitGeometry

/-!
# Reflection membership of the normalizer

Minimize negative height in a right coset of the reflection group.
An inversion on a simple root would increase height. Hence an extremal
member preserves the chamber and is the identity.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

theorem normalizer_reflections (red : G.Reductive) (d : F.Data)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap) :
    w.toLinearMap ∈ d.reflections := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  let P (m : G.Point K) := ∃ v : F.P ≃ₗ[ℤ] F.P,
    F.Implements m v.toLinearMap ∧ w.toLinearMap * v.toLinearMap ∈ d.reflections
  have hp : P n⁻¹ := by
    refine ⟨w.symm,hn.inv_equiv,?_⟩
    have he : w.toLinearMap * w.symm.toLinearMap = 1 := LinearMap.ext w.apply_symm_apply
    rw [he]
    exact d.reflections.one_mem
  obtain ⟨m,⟨u,hu,hu'⟩,v,hm,hmax⟩ := minimum_realized F P
    (fun z => -d.height (z d.rootSum)) ⟨n⁻¹,hp,w.symm,hn.inv_equiv⟩
  have he : u = v := LinearEquiv.ext fun i => DFunLike.congr_fun (hu.unique hm) i
  subst u
  have hpos : ∀ a ∈ simpleRoots d.roots, v a ∈ d.roots := by
    intro a ha
    have ha' := (mem_simpleRoots.mp ha).1
    rcases moved_root rank.support ha' hm with h|h
    · exact h
    let s := reflEquiv d a ha'
    let r := p.root a ha'
    have hmr : F.Implements (m * r.n) (s.trans v).toLinearMap := hm.mul r.implements
    have hp' : P (m * r.n) := by
      refine ⟨s.trans v,hmr,?_⟩
      change w.toLinearMap * (v.toLinearMap * d.rootReflection a) ∈ d.reflections
      rw [← mul_assoc]
      exact d.reflections.mul_mem hu' (d.reflection_mem a ha')
    have hle := neg_le_neg_iff.mp (hmax _ hp' _ hmr)
    exact ((right_increases rank.support ha' h).not_ge hle).elim
  have hv : v.toLinearMap = 1 :=
    LinearMap.ext (preserves_pos_id red d hm (positives_of_simple rank.support hm hpos))
  rwa [hv,mul_one] at hu'

theorem weyl_of_normalizer (red : G.Reductive) (d : F.Data)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : n⁻¹ = n) : WeylInvolution d w := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  exact WeylInvolution.of_reflections rank.support.signed
    (fun x => by simpa only [action_involutive hn hi] using w.symm_apply_apply x)
    (normalizer_reflections red d hn)


end PhaseTwo.Rep
