import PhaseTwo.ManuscriptNormalPair
import PhaseTwo.CoverAscentLaurent
import PhaseTwo.DerivedCoverRootKernel
import PhaseTwo.DerivedCoverRootSpan

/-!
# Fundamental weights of a simply connected group

Identify both kernels on the algebra of the diagonalizable kernel itself.
This detects any two-primary defect invisible on ground-field points.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Manuscript.PeterWeyl
open scoped Classical Pointwise TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {q : d.SectionData} {a b : F.P} {x y z : A} {m : ℕ}
    [AddCommGroup C] [Module K C] {V : G.Representation C} {f : A →ₗ[K] C}
    {e : C →ₗ[K] K}
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptOrdinary
open CharTwo.Extension.WeylInvolutions
open CharTwo.PhaseTwo.AC _root_.PhaseTwo.DerivedCover
open CharTwo.Extension.FaceData CharTwo.ExtensionA204.IntegrationDischarge

theorem coordinates (hs : Semisimple G) (hc : SimplyConnected G) (d : F.Data) :
    Function.Bijective (restriction d) := by
  refine ⟨restriction_injective hs.reductive hs.perfect d,fun u => ?_⟩
  obtain ⟨e,_⟩ := _root_.PhaseTwo.CoverAscent.hull_inverse hs
  have h : SchemeCover e.hom := ⟨hs.reductive,isogeny_of_iso e,hc⟩
  obtain ⟨q⟩ := h.based hs.reductive d
  let R := KernelAlgebra d
  let X := RootKernel.group d
  let p := (RootKernel.points d R).trans (q.kernelEquiv h R)
  have ht : X.generic = (1 : X.Point R) := by
    apply p.injective
    rw [map_one]
    apply Subtype.ext
    have hz : e.hom.point (p X.generic).val = 1 := (p X.generic).property
    rw [← e.inv_point (p X.generic).val,hz,map_one]
    rfl
  change u ∈ (restriction d).range
  apply (Submodule.Quotient.mk_eq_zero _).mp
  let a : KernelChars d := Submodule.Quotient.mk u
  have he : (AddMonoidAlgebra.single a 1 : KernelAlgebra d) = 1 := by
    change X.generic.eval _ = _
    rw [ht,Point.one_eval]
    exact (congrArg (algebraMap K (KernelAlgebra d)) (RootKernel.counit a)).trans (map_one _)
  change (AddMonoidAlgebra.single a 1 : KernelAlgebra d) = AddMonoidAlgebra.single 0 1 at he
  change a = 0
  by_contra hn
  have he' := congrArg (fun f : KernelAlgebra d => f.coeff a) he
  simp [AddMonoidAlgebra.coeff_single,hn] at he'

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem opposite (o : d.Opposes) (w : d.Representative) (x : F.P) (i : Node d) :
    restriction d (-d.w₀ x) i = restriction d x (opp o w.involutive i) := by
  have h := o.pair w x (opp o w.involutive i).val (node_root _)
  change Lattice.pair (-d.w₀ x) (d.coroot (-d.w₀ (-d.w₀ i.val))) = _ at h
  rw [map_neg,w.involution,neg_neg] at h
  exact h

end
end PhaseTwo.ManuscriptNormal
