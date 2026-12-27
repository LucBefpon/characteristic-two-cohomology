import PhaseTwo.RepPositiveKernel

/-!
# Matching an involutive lift of the longest element to the cascade

Torus conjugacy of the two involutive lifts and intersection of the
open Borel orbits give the required Borel translate of the Lie point.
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
open CharTwo.AstraSprint.TheoremD
open CharTwo.Highest
open Module
open CharTwo.ExtensionA204.IntegrationDischarge

theorem match_cascade (red : G.Reductive) (r : d.CascadeParameters) (x : Null G)
    (hn : F.Implements (expPoint red x).val d.w₀.toLinearMap) :
    ∃ b ∈ F.plus, localAd b r.X = x.val := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨hr,hX,_,o⟩ := r.manuscript red
  let := o.group.domain
  let X : Null G := ⟨r.X,hX⟩
  obtain ⟨t,ht,ht'⟩ := conjugate_lifts_by_torus red d hn (cascade_implements red r)
    (inv_eq_of_mul_eq_one_right (by rw [← sq]; exact (expPoint red x).property))
    (inv_eq_of_mul_eq_one_right (by rwa [← sq]))
  obtain ⟨a,ha,hopen⟩ := borel_orbit_open_of_detects o.group.detects
  have hnz : frobExpRingHom red a ≠ 0 := by
    intro hz
    have h4 := frobPsiRingHom_comp_frobExpRingHom red a
    rw [hz,map_zero] at h4
    exact pow_ne_zero 4 ha h4.symm
  have hh : ¬ ∀ b ∈ F.plus, b.eval (pull red X (frobExpRingHom red a)) = 0 :=
    fun h => hnz (o.lie.detects _ h)
  push Not at hh
  obtain ⟨b,hb,he⟩ := hh
  rw [pull_apply,frobExpRingHom_eval] at he
  obtain ⟨c,hc,hc'⟩ := hopen (involutionEval (expPoint red (tr X b)).val
    (expPoint red (tr X b)).property) (fun h => he (by rw [h,sq,zero_mul]))
  have hconj : (expPoint red (tr X b)).val = c * r.n * c⁻¹ := by
    have h := involution_orbit_test r.n hr red.smooth c
    rw [← hc',show base K r.n = r.n from rfl] at h
    exact Point.ext h
  let u := t * c⁻¹ * b
  have hu : u ∈ F.plus := F.plus.mul_mem (F.plus.mul_mem (F.torus_plus ht) (F.plus.inv_mem hc)) hb
  refine ⟨u,hu,?_⟩
  suffices h : tr X u = x from congrArg Subtype.val h
  apply (expEquiv red).injective
  apply Subtype.ext
  change (expPoint red (tr X u)).val = (expPoint red x).val
  have e : (expPoint red (tr X b)).val = b * (expPoint red X).val * b⁻¹ :=
    expPoint_equivariant red b X
  calc
    _ = u * (expPoint red X).val * u⁻¹ := expPoint_equivariant red u X
    _ = t * c⁻¹ * (b * (expPoint red X).val * b⁻¹) * (t * c⁻¹)⁻¹ := by
      unfold u
      group
    _ = t * r.n * t⁻¹ := by rw [← e,hconj]; group
    _ = _ := ht'

theorem cascade_independent (red : G.Reductive) (r : d.CascadeParameters)
    (h : ∀ v ∈ unipotentLie F d, G.model.ad r.X v = 0 → v = 0) :
    LinearIndependent (ZMod 2) (fun i : d.cascade => OrbitLattice.reduce (d.coroot i.val)) := by
  obtain ⟨p,hs,he⟩ := r.extend red
  have hX : (p.curve (hs.support.strong p)).tangent = r.X := (r.realizes he).2.2 _
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let aK : d.cascade → K := fun j => zmod2Cast K (a j)
  have hz : p.orbitPlus aK = 0 := by
    apply h
    · rw [unipotentLie_eq_span red F d hs,RootGroups.orbitPlus,Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨j.val,d.recursion.subset j.property⟩,rfl⟩
    rw [← hX]
    exact cascade_coroot_kernel_vector hs a ha
  have hu : p.orbitBlockFrame (aK,0,0) = 0 := by
    rw [p.orbitBlockFrame_apply]
    simp only [hz,map_zero,add_zero]
  have heq := p.orbitBlockFrame_injective hs (hu.trans (map_zero _).symm)
  have hai : aK i = 0 := congrArg (fun z : d.OrbitBlock => z.1 i) heq
  exact (zmod2Cast K).injective (hai.trans (map_zero _).symm)

theorem positive_kernel_dense (red : G.Reductive) (d : F.Data) (x : Null G)
    (hd : DenseConeOrbit red x) (hn : F.Implements (expPoint red x).val d.w₀.toLinearMap)
    (h : ∀ v ∈ unipotentLie F d, G.model.ad x.val v = 0 → v = 0) :
    FixesKernelAt red x := by
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨b,hb,he⟩ := match_cascade red r x hn
  apply (single_point_iff_at_flag red hd d).mpr
  apply cascade_independent red r
  intro v hv had
  apply (localAdEquiv b).injective
  rw [map_zero]
  apply h _ (positive_invariant red d hb hv)
  rw [← he,AffineGroup.localAd_ad,had,map_zero]


end PhaseTwo.Rep
