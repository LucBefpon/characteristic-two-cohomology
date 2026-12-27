import PhaseTwo.RepRationalMove
import PhaseTwo.RepKernelLift

/-!
# Restricting the infinitesimal stabilizers to the unipotent radical

The first two arguments adapt the sign and invariance calculations
of `IntegrationDischarge` to open Weyl labels with fixed roots.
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

theorem positive_invariant (red : G.Reductive) (d : F.Data)
    {b : G.Point K} (hb : b ∈ F.plus) {v : G.lie} (hv : v ∈ unipotentLie F d) :
    localAd b v ∈ unipotentLie F d := by
  apply subgroupLie_localAd_mem _ hv
  intro u hu
  have huU : u ∈ F.U := by
    rw [(d.radicals red).1]
    exact hu
  have h := unipotents_conj (B := F.plus) (C := F.plus) (t := b⁻¹) huU
    (by rw [inv_inv]; exact F.plus.mul_mem (F.plus.mul_mem hb huU.1) (F.plus.inv_mem hb))
  rw [inv_inv] at h
  change b * u * b⁻¹ ∈ (F.T.rising d.twiceRho : Set (G.Point K))
  rwa [← (d.radicals red).1]

theorem positive_support (red : G.Reductive) (d : F.Data) {v : G.lie}
    (hv : v ∈ unipotentLie F d) {a : F.P} (ha : d.weightProj a v ≠ 0) : a ∈ d.roots := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have hs : p.RootSpaces := rank.spaces hd
  rw [unipotentLie_eq_span red F d hs] at hv
  by_contra hn
  apply ha
  refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy => by
    rw [map_add,hx,hy,add_zero]) (fun c x _ hx => by rw [map_smul,hx,smul_zero]) hv
  rintro _ ⟨i,rfl⟩
  exact d.weightProj_other (fun h => hn (h ▸ i.property)) (p.root _ i.property).plus.vector_weight

theorem positive_mem (red : G.Reductive) {v : G.lie} {a : F.P} (ha : a ∈ d.roots)
    (hw : F.T.Weight a v) : v ∈ unipotentLie F d := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have hs : p.RootSpaces := rank.spaces hd
  rw [unipotentLie_eq_span red F d hs]
  obtain ⟨c,rfl⟩ := hs.plus a ha v hw
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩)

theorem positive_fixed (red : G.Reductive) (d : F.Data) {v : G.lie} {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hu : v ∈ unipotentLie F d) (hv : localAd n v = v)
    {a : F.P} (ha : d.weightProj a v ≠ 0) : w a ∈ d.roots := by
  apply positive_support red d hu
  rw [← hv,normalizer_projection hn]
  exact (localAdEquiv n).map_ne_zero_iff.mpr ha

theorem positive_fix_implies_ad_zero (red : G.Reductive) (x : Null G)
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (hp : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    {v : G.lie} (hu : v ∈ unipotentLie F d) (hv : localAd (expPoint red x).val v = v) :
    G.model.ad x.val v = 0 := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have hs : p.RootSpaces := rank.spaces hd
  apply LinearMap.mem_ker.mp
  apply d.weightProj_induction
  intro a
  by_cases hz : d.weightProj a v = 0
  · rw [hz]
    exact Submodule.zero_mem _
  have ha := positive_support red d hu hz
  have hw := positive_fixed red d hn hu hv hz
  have hf : a ∈ fixedRoots d w := Finset.mem_filter.mpr
    ⟨(d.mem_signedRoots _).mpr (Or.inl ha),(hp _ ha).resolve_right (hs.support.signed.asymmetric hw)⟩
  exact fixed_root_ad_zero red x hs hd hn hf (d.weightProj_weight a v)

theorem positive_longest (red : G.Reductive) (d : F.Data) {n : G.Point K}
    (hn : F.Implements n d.w₀.toLinearMap)
    (ho : ∀ a ∈ d.roots, -d.w₀ a ∈ d.roots)
    {v : G.lie} (hu : v ∈ unipotentLie F d) (hv : localAd n v = v) : v = 0 := by
  let := red.domain
  obtain ⟨r,_⟩ := root_structure K G red F d
  rw [← d.adSplit.sum_proj v]
  apply Finset.sum_eq_zero
  intro a _
  change d.weightProj a v = 0
  by_contra hz
  exact r.support.signed.asymmetric (positive_fixed red d hn hu hv hz)
    (ho a (positive_support red d hu hz))


end PhaseTwo.Rep
