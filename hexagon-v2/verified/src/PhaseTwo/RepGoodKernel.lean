import PhaseTwo.RepRootImage
import PhaseTwo.RepMovedFace
import PhaseTwo.RepOrbitD

/-!
# Good filtration forces the kernel test on any orbit

At an open normalizer the positive roots of the moving Levi are outside
the face subsystem. The partial-cell calculation kills the infinitesimal
unipotent stabilizer in this Levi. Applying the dense-orbit criterion
there proves necessity, even for an arbitrary intermediate ring.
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
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood
open CharTwo.Vertex CharTwo.Symbol CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open scoped Classical

variable {J : Finset F.P} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Highest

variable [Algebra.FiniteType K B] {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data}
    {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P}

theorem moving_support (redL : L.Reductive) (h : RootPosition d ι dL e w)
    {v : L.lie} (hv : v ∈ unipotentLie FL dL) {a : F.P}
    (ha : d.weightProj a (ι.tangent v) ≠ 0) : a ∈ d.roots ∧ -w a ∈ d.roots := by
  let := redL.domain
  obtain ⟨rank,hr⟩ := root_structure K L redL FL dL
  let p := rank.rootGroups hr
  have hs : p.RootSpaces := rank.spaces hr
  rw [unipotentLie_eq_span redL FL dL hs] at hv
  by_contra hn
  apply ha
  refine Submodule.span_induction ?_ (by rw [map_zero,map_zero]) (fun x y _ _ hx hy => by
    rw [map_add,map_add,hx,hy,add_zero]) (fun c x _ hx => by rw [map_smul,map_smul,hx,smul_zero]) hv
  rintro _ ⟨i,rfl⟩
  apply d.weightProj_other _ (embedded_weight h.matches (p.root _ i.property).plus.vector_weight)
  intro he
  subst a
  obtain ⟨hi,hw⟩ := (h.positive _).mp i.property
  exact hn ⟨hi,by rw [hw,neg_neg]; exact hi⟩

theorem good_unipotent (red : G.Reductive) (x : Null G) (g : G.Point K)
    (ho : OpenAt F (expPoint red (tr x g)).val)
    (hn : F.Implements (expPoint red (tr x g)).val w.toLinearMap) (hw : WeylInvolution d w)
    (hp : ∀ b ∈ d.roots, w b = b ∨ -w b ∈ d.roots)
    (h : GoodIntermediate d (closureAction red.smooth x.property)) :
    ∀ v : G.lie, G.model.ad (tr x g).val v = 0 →
      (∀ a : F.P, d.weightProj a v ≠ 0 → a ∈ d.roots ∧ -w a ∈ d.roots) → v = 0 := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K (Coord x.property) :=
    Algebra.FiniteType.of_surjective _ (quotient_surjective x.property)
  obtain ⟨J,⟨hj,hf,_⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨u⟩ := hf.upper
  obtain ⟨r⟩ := hf.graded
  let m := moved_cone_model red x g
  let hX := cone_full red (tr x g)
  have hi : w.symm = w := LinearEquiv.ext fun a =>
    w.injective ((w.apply_symm_apply a).trans (hw.involutive a).symm)
  intro v hv ha
  apply good_detects red (m.chain red.smooth hX) (m.bounds red.smooth hX)
    (paired_detects red x g ho).1 u r hj h v
  · rw [model_differential red.smooth m,coneDifferential_ker]
    exact hv
  intro a hne
  exact outside_of_moving red x g u hj hn hi hp (ha a hne).1 (ha a hne).2

theorem intermediate_implies_kernel (red : G.Reductive) (x : Null G) (d : F.Data)
    (h : GoodIntermediate d (closureAction red.smooth x.property)) : FixesKernelAt red x := by
  obtain ⟨g,hg,w,hn,hw,ho,hp⟩ := exists_unobstructed red d x
  have he := good_unipotent red x g hg hn hw hp h
  let H := moving_group F (expPoint red (tr x g)).val
  obtain ⟨redL,hι,ht,FL,dL,e,z,hpos,hz,hd,hnL⟩ := moving_point red d (tr x g) hn
  have hl := positive_kernel_dense redL dL z hd hnL (by
    intro v hv had
    apply (Hull.incl H).inj_tangent hι.1
    rw [map_zero]
    apply he
    · rw [← hz]
      change G.model.ad ((Hull.incl H).tangent z.val) _ = 0
      rw [← tangent_bracket,had,map_zero]
    exact fun _ => moving_support redL hpos hv)
  have ht' : subgroupLie F.T.τ.range ≤ (Hull.incl H).tangent.range := by
    rw [Hull.tangent]
    exact lie_mono ht
  apply (fixes_kernel_tr red x g).mp
  apply (fixes_kernel_iff_levi red redL hι _ z hz hd hpos ht' hw ho hn).mpr
  exact (single_point_iff redL hd).mp hl

theorem orbit_good_iff (red : G.Reductive) (x : Null G) (d : F.Data) :
    GoodNormalization d (closureAction red.smooth x.property) ↔ FixesKernelAt red x :=
  ⟨fun h => intermediate_implies_kernel red x d (intermediate_of_normalization h),
    kernel_implies_good red x d⟩

theorem orbit_intermediate_iff (red : G.Reductive) (x : Null G) (d : F.Data) :
    GoodIntermediate d (closureAction red.smooth x.property) ↔ FixesKernelAt red x :=
  ⟨intermediate_implies_kernel red x d,
    fun h => intermediate_of_normalization (kernel_implies_good red x d h)⟩


end PhaseTwo.Rep
