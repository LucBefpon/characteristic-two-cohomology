import SpinFamilyMap
import SpinVectorDimension

/-!
# The high-rank B and D families cover the special orthogonal group

This uses the all-algebra axis calculation, including its value after
passing to the quotient by u - 1. In particular the resulting projection
is a central isogeny of affine groups in the sense of the release.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n r : ℕ} {alt : Bool}
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (M : Orthogonal.Vector d n alt)

theorem vector_matrix (x : G.Point R) :
    matrix ((ambientMap M.red M.family).point x) = M.vectorHom x := by
  rcases subsingleton_or_nontrivial R with h|h
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  exact ambientMap_eq M.red M.family x

theorem vector_kernel (x : G.Point R) :
    (projection M.red M.family).point x = 1 ↔ ∃! u : Rˣ, u^2 = 1 ∧ M.spinAxis u = x := by
  rw [← toMatrix_injective.eq_iff,map_one,← M.kernel_iff]
  exact iff_of_eq (congrArg (· = 1) (vector_matrix M x))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem spinAxis_extend (u : Rˣ) (f : R →ₐ[K] S) :
    Point.extend f (M.spinAxis u) = M.spinAxis (Units.map f.toRingHom.toMonoidHom u) := by
  rw [Orthogonal.Vector.spinAxis,MonoidHom.comp_apply,F.T.splitMap.natural,
    Orthogonal.Vector.spinAxis,MonoidHom.comp_apply]
  apply congrArg (F.T.splitMap.hom S)
  funext i
  exact map_zpow (Units.map f.toRingHom.toMonoidHom) u (M.c.axis i)

theorem vector_control : KernelControl (ambientMap M.red M.family) := by
  have he {T : Type} [CommRing T] [Algebra K T] {x : G.Point T}
      (h : (ambientMap M.red M.family).point x = 1) : M.vectorHom x = 1 := by
    rw [← vector_matrix M,h,map_one]
  refine ⟨fun _ h => M.central (he h),?_⟩
  intro T _ _ x h
  obtain ⟨u,⟨hu,rfl⟩,_⟩ := M.kernel_iff.mp (he h)
  refine ⟨u.val,?_,?_⟩
  · simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val hu
  rw [spinAxis_extend,show Units.map (atOne K u.val).toRingHom.toMonoidHom u = 1 from
    Units.ext (reduce_unit K u.val),map_one]

theorem vector_comparison : Comparison M.red M.family :=
  comparison _ _ (vector_control M) (vector_bound M)

theorem vector_cover : SchemeCover (projection M.red M.family) :=
  ⟨M.red,(vector_comparison M).cover,(Perpendicular.simply M.red M.c.coords).2⟩

theorem vector_fppf :
    Fppf (projection M.red M.family).pull.toRingHom := (vector_comparison M).fppf

theorem vector_preimage (hr : 1 ≤ r) (hu : r ≤ n) (he : alt = true → Even r) :
    Small.Result M.red (projectedIdeal (projection M.red M.family) r) := by
  rw [projectedIdeal_eq]
  exact Small.preimage_vector M hr hu he

#print axioms vector_comparison
#print axioms vector_cover
#print axioms vector_fppf
#print axioms vector_kernel
#print axioms vector_preimage

end
end PhaseTwo.ManuscriptLate.SpinComparison
