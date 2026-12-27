import PhaseTwo.RepPositive

/-!
# The unipotent test in the moving Levi

Both ambient intersections have the same dimension by Borel
conjugacy. One is already contained in the other by the fixed
root calculation. This gives equality before translation.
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

theorem rational_positive (red : G.Reductive) (x : Null G) (g : G.Point K)
    (ho : OpenAt F (expPoint red (tr x g)).val)
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements (expPoint red (tr x g)).val w.toLinearMap)
    (hp : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (h : OrbitRational red x) :
    ∀ v ∈ unipotentLie F d, G.model.ad (tr x g).val v = 0 →
      localAd (expPoint red (tr x g)).val v = v := by
  let := G.finite_lie
  obtain ⟨b,hb,he⟩ := rational_move red x g ho h
  let z := tr x g
  let n := (expPoint red z).val
  let M := unipotentLie F d ⊓ (G.model.ad z.val).ker
  let N := unipotentLie F d ⊓ (diffOp n).ker
  have hle : N ≤ M := fun v hv =>
    ⟨hv.1,positive_fix_implies_ad_zero red z hn hp hv.1 ((mem_diff_kernel n v).mp hv.2)⟩
  have hm : ∀ v ∈ M, localAd b v ∈ N := fun v hv =>
    ⟨positive_invariant red d hb hv.1,(mem_diff_kernel n _).mpr (he v hv.2)⟩
  let f : M →ₗ[K] N := (localAd b).restrict hm
  have hi : Function.Injective f := fun a c hac => Subtype.ext
    ((localAdEquiv b).injective (congrArg Subtype.val hac))
  have heq : N = M := Submodule.eq_of_le_of_finrank_le hle
    (LinearMap.finrank_le_finrank_of_injective hi)
  intro v hv had
  have hv' : v ∈ N := heq.ge ⟨hv,had⟩
  exact (mem_diff_kernel n v).mp hv'.2

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}

theorem positive_tangent (red : G.Reductive) (redL : L.Reductive)
    (h : RootPosition d ι dL e w)
    {v : L.lie} (hv : v ∈ unipotentLie FL dL) : ι.tangent v ∈ unipotentLie F d := by
  let := redL.domain
  obtain ⟨r,hd⟩ := root_structure K L redL FL dL
  let p := r.rootGroups hd
  have hs : p.RootSpaces := r.spaces hd
  rw [unipotentLie_eq_span redL FL dL hs] at hv
  change v ∈ (unipotentLie F d).comap ι.tangent
  refine Submodule.span_le.mpr ?_ hv
  rintro _ ⟨i,rfl⟩
  exact positive_mem red ((h.positive _).mp i.property).1
    (embedded_weight h.matches (p.root _ i.property).plus.vector_weight)

theorem positive_kernel_levi (red : G.Reductive) (redL : L.Reductive)
    (hι : IsLevi ι) (z : Null L) (h : RootPosition d ι dL e w)
    (hn : FL.Implements (expPoint redL z).val dL.w₀.toLinearMap)
    (ht : ∀ v ∈ unipotentLie F d, G.model.ad (lieImage ι z).val v = 0 →
      localAd (expPoint red (lieImage ι z)).val v = v) :
    ∀ v ∈ unipotentLie FL dL, L.model.ad z.val v = 0 → v = 0 := by
  intro v hv had
  apply positive_longest redL dL hn _ hv
  · apply ι.inj_tangent hι.1
    rw [Hom.adjoint_map,← expPoint_levi redL red ι hι z]
    apply ht _ (positive_tangent red redL h hv)
    change G.model.ad (ι.tangent z.val) _ = 0
    rw [← tangent_bracket,had,map_zero]
  intro a ha
  rw [h.negative a ((dL.mem_signedRoots _).mpr (Or.inl ha)),neg_neg]
  exact ha


end PhaseTwo.Rep
