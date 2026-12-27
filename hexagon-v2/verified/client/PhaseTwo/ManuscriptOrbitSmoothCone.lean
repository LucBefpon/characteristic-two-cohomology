import PhaseTwo.ManuscriptOrbitSmoothTests

/-!
# Smoothness at the vertex of the reduced nullcone

If the root lines account for all tangent directions, every toral
linear form vanishes on the nullcone. Its infinitesimal derivative
on each opposite root pair forces the coroot to be divisible by two.
Conversely the toral projections vanish under this parity assumption,
so the root coordinates generate the cone ring.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity


omit [IsAlgClosed K] in
theorem twice (K : Type) [Field K] [CharP K 2] {r : ℕ} (a : CharTwo.Lattice r)
    (h : ∀ i, (a i : K) = 0) : ∃ z : CharTwo.Lattice r, a = (2 : ℤ) • z := by
  have hu (i) : (2 : ℤ) ∣ a i := (CharP.intCast_eq_zero_iff K 2 _).mp (h i)
  choose z hz using hu
  exact ⟨z,funext hz⟩

omit [IsAlgClosed K] in
theorem generated (D : Subalgebra K G.Cone)
    (h : ∀ f : G.lie →ₗ[K] K, lin G f ∈ D) (z : G.Cone) : z ∈ D := by
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective z
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes]; exact D.algebraMap_mem _
  | add u v hu hv => rw [map_add]; exact D.add_mem hu hv
  | mul_X u i hu =>
    rw [map_mul,← G.model.linear_coord]
    exact D.mul_mem hu (h _)

namespace Axes
variable (P : Axes d)

def base (P : Axes d) : Subalgebra K G.Cone :=
  Algebra.adjoin K (Set.range fun i => lin G (P.coor i))

theorem base_mem (i : d.signedRoots) : lin G (P.coor i) ∈ P.base :=
  Algebra.subset_adjoin (Set.mem_range_self i)

theorem root_part (D : Subalgebra K G.Cone) (hD : P.base ≤ D)
    (h : ∀ f : G.lie →ₗ[K] K, lin G (f.comp (d.weightProj 0)) ∈ D) :
    ∀ z, z ∈ D := by
  apply generated
  intro f
  have hx : lin G f = lin G (f.comp (d.weightProj 0)) +
      ∑ i, f (d.signedVector i) • lin G (P.coor i) := by
    apply Ground.cone_ext
    intro x
    change ev x _ = ev x _
    rw [ev_lin,map_add,ev_lin,LinearMap.comp_apply,map_sum]
    conv_lhs => rw [P.expand x,map_add,map_sum]
    apply congrArg (_ + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,ev_lin,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [hx]
  exact D.add_mem (h _) (D.sum_mem fun i _ => D.smul_mem (hD (P.base_mem i)) _)

theorem generated_of_even (red : G.Reductive) (he : CorootsEven d) :
    ∀ z, z ∈ P.base := by
  apply P.root_part _ le_rfl
  intro f
  have hh : lin G (f.comp (d.weightProj 0)) = 0 := by
    apply Ground.cone_ext
    intro x
    change ev x _ = ev x _
    rw [ev_lin,LinearMap.comp_apply,P.toral_vanish he red,map_zero,map_zero]
  rw [hh]
  exact P.base.zero_mem

include P in
theorem coroots_even (red : G.Reductive)
    (hd : finrank K (tangentSpace (atZero G)) = d.signedRoots.card) :
    CorootsEven d := by
  have ht (u : F.P) : lin G (toralCoord d u) = 0 := by
    apply Ground.cone_ext
    intro x
    have h := P.cone_bound.2 hd (lin G (toralCoord d u))
      (fun i => (coeff_linear _ _).trans (toralCoord_root _ _ i)) (lineFirst x)
    change coeffAt x 1 (lin G (toralCoord d u)) = 0 at h
    exact (ev_lin x _).trans ((coeff_linear x _).symm.trans (h.trans (map_zero (ev x)).symm))
  intro a ha
  apply twice K
  intro i
  let r := P.roots.root a ha
  have h := (linear_iff red (toralCoord d (unitVector i))).mp
    (show lin G _ ∈ Set.range (evalExt red) from ⟨0,by rw [map_zero,ht]⟩)
    ⟨r.minus.vector,r.minus.vector_square⟩ r.plus.vector
  change toralCoord _ _ (G.model.ad r.minus.vector r.plus.vector) = 0 at h
  rw [r.coroot_bracket ha,toralCoord_at _ _ r.coroot_mem,r.coroot_pair] at h
  have he : Lattice.pair (unitVector i) (d.coroot a) = d.coroot a i := by
    rw [← pair_unit (d.coroot a) i]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rwa [he] at h

end Axes

theorem cone_vertex (red : G.Reductive) (d : F.Data) :
    finrank K (tangentSpace (atZero G)) = d.D ↔ CorootsEven d := by
  obtain ⟨P⟩ := axes red d
  obtain ⟨hl,_⟩ := P.cone_bound
  obtain ⟨hd,he⟩ := dimension_bound red d
  constructor
  · intro h
    exact P.coroots_even red (le_antisymm (h.le.trans hd) hl)
  intro h
  rw [he.mpr (h.orthogonal red)]
  refine le_antisymm ?_ hl
  rw [← Fintype.card_coe]
  exact upper _ (fun i => lin G (P.coor i)) (P.generated_of_even red h)

end PhaseTwo.ManuscriptOrbit.Smooth
