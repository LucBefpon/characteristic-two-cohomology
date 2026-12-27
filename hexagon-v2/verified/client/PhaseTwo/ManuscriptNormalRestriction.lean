import PhaseTwo.ManuscriptEarlyPWExact
import PhaseTwo.ManuscriptEarlyHullLift
import PhaseTwo.ManuscriptOrdinary

/-!
# Restriction from the regular biaction to a spherical orbit ring

The linear map is equivariant for diagonal restriction. Evaluation at the
chosen point detects highest vectors and agrees with the Peter–Weyl test.
These features control the entire highest projection of a pure row.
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

structure Restricts (q : d.SectionData) (V : G.Representation C) (f : A →ₗ[K] C)
    (e : C →ₗ[K] K) : Prop where
  act : ∀ g x, V.onPoints g (f x) = f (G.diagonal g x)
  test : ∀ x, e (f x) = q.big.test x
  detects : ∀ i v, d.weights.Highest V.onPoints i v → e v = 0 → v = 0

namespace Restricts
variable (r : Restricts q V f e)
include r

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem weight (j : F.P × F.P) (x : A) :
    f (q.big.decomposition.proj j x) ∈ d.weight V (j.1+j.2) := by
  have h := d.sumLaw.restrict_eig G.diagonal_biaction
    (q.big.decomposition.weight_proj j x)
  exact (d.weights.mem_eig _).mpr fun t ht => by
    rw [r.act,(d.weights.mem_eig _).mp h t ht,map_smul]
    rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem level {l : ℤ} (hx : x ∈ q.big.decomposition.level l) :
    f x ∈ d.W V l := by
  intro g i hi
  rw [r.act,G.diagonal_biaction]
  let w := G.biaction (g,g) x
  rw [← q.big.decomposition.sum_proj (G.biaction (g,g) x),map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : l < q.big.weights.ht j
  · rw [hx (g,g) j hj,map_zero,map_zero]
  apply (d.split V).proj_other _ (r.weight j w)
  intro he
  change l < d.height i at hi
  rw [he,d.height_add] at hi
  exact hj hi

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem projection {l : ℤ}
    {i : F.P × F.P}
    (h : ∀ j, q.big.weights.ht j = l → j ≠ i → q.big.decomposition.proj j x = 0)
    {a : F.P} (ha : d.height a = l) :
    (d.split V).proj a (f x) = if a = i.1+i.2 then f (q.big.decomposition.proj i x) else 0 := by
  have sum : (d.split V).proj a (f x) =
      (d.split V).proj a (f (q.big.decomposition.proj i x)) := by
    conv_lhs => rw [← q.big.decomposition.sum_proj x,map_sum,map_sum]
    apply Finset.sum_eq_single i
    · intro j _ hne
      by_cases he : a = j.1+j.2
      · have hv : q.big.weights.ht j = l := by
          rw [he,d.height_add] at ha
          exact ha
        rw [h _ hv hne,map_zero,map_zero]
      exact (d.split V).proj_other he (r.weight j x)
    intro hi'
    rw [show q.big.decomposition.proj i x = 0 from q.big.decomposition.zero_outside hi',
      map_zero,map_zero]
  rw [sum]
  split
  · next he => rw [he]; exact (d.split V).proj_same (r.weight i x)
  · next he => exact (d.split V).proj_other he (r.weight i x)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem test_injective {i : F.P} {u v : C} (hu : d.weights.Highest V.onPoints i u)
    (hv : d.weights.Highest V.onPoints i v) (he : e u = e v) : u = v := by
  apply sub_eq_zero.mp
  apply r.detects i _ ⟨Submodule.sub_mem _ hu.1 hv.1,fun g hg => by
    rw [map_sub,hu.2 g hg,hv.2 g hg]⟩
  rw [map_sub,he,sub_self]

end Restricts

end
end PhaseTwo.ManuscriptNormal
