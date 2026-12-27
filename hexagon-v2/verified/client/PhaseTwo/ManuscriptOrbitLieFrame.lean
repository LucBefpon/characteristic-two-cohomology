import PhaseTwo.ManuscriptOrbitLieFiber
import PhaseTwo.ManuscriptOrbitLieStep

/-!
# A basis for Lie C₋ with lifts and ambient coordinate functions

The dual coordinates give an expansion over any test algebra. Every
such displacement is realized by a product of first-order elements
of the upper group.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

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


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

structure Frame (y : Null Y) (V : Submodule K Y.lie) where
  size : ℕ
  lift : Fin size → Y.lie
  form : Fin size → Module.Dual K Y.lie
  mem : ∀ i, Y.model.ad y.val (lift i) ∈ V
  dual : ∀ i j, form i (Y.model.ad y.val (lift j)) = if i = j then 1 else 0
  sum : ∀ z ∈ V, ∑ i, form i z • Y.model.ad y.val (lift i) = z

variable {V : Submodule K Y.lie} {u : Module.Dual K Y.lie →ₗ[K] R}

omit [IsAlgClosed K] in
theorem frame_exists (h : V ≤ (Y.model.ad y.val).range) : Nonempty (Frame y V) := by
  let := Y.finite_lie
  let b := Module.finBasis K V
  choose v hv using fun i => h (b i).property
  choose f hf using fun i => (b.coord i).exists_extend
  have he (i) (z : V) : f i z.val = b.repr z i := DFunLike.congr_fun (hf i) z
  refine ⟨⟨_,v,f,fun i => (hv i).symm ▸ (b i).property,?_,?_⟩⟩
  · intro i j
    rw [hv,he,Module.Basis.repr_self,Finsupp.single_apply]
    split_ifs <;> first | rfl | solve_by_elim [Eq.symm]
  intro z hz
  let z' : V := ⟨z,hz⟩
  have hs := congrArg V.subtype (b.sum_repr z')
  rw [map_sum] at hs
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hs
  rw [map_smul,hv,← he]
  rfl

namespace Frame

omit [IsAlgClosed K] in
theorem expansion (q : Frame y V) (hu : first V u) (f : Module.Dual K Y.lie) :
    u f = ∑ i, f (Y.model.ad y.val (q.lift i)) • u (q.form i) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  have he := congrArg f (q.sum _ (hu.1 l))
  rw [map_sum,coeff_apply] at he
  rw [map_sub,sub_eq_zero,← he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,map_smul,coeff_apply,smul_eq_mul,smul_eq_mul,mul_comm]


omit [Algebra.FiniteType K C] in
theorem product (q : Frame y (minus π F w)) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (hu : first (minus π F w) u) (s : Finset (Fin q.size)) :
    ∃ g : Y.Point R, (∀ f : Module.Dual K Y.lie,
      diff redY y g f = ∑ i ∈ s, f (Y.model.ad y.val (q.lift i)) • u (q.form i)) ∧
      ∀ a : A, (∀ i, Cartier.field Y (q.lift i) a = 0) → ∀ h : Y.Point R, (h*g).eval a = h.eval a := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,fun f => by rw [diff,sub_self,LinearMap.zero_apply,Finset.sum_empty],
      fun _ _ _ => by rw [mul_one]⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,hg'⟩ := ih
    obtain ⟨z,hz⟩ := linear_element redY (q.lift i) (hu.2 (q.form i))
    refine ⟨g*z,fun f => ?_,fun a ha h => ?_⟩
    · rw [diff_mul hπ (hz.kernel (hu.2 _) (q.mem i).1 redY),LinearMap.add_apply,
        hz.diff,hg,Finset.sum_insert hi,add_comm]
    rw [← mul_assoc,hz.translate,ha,map_zero,zero_mul,add_zero,hg' _ ha]

omit [Algebra.FiniteType K C] in
theorem realize (q : Frame y (minus π F w)) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (hu : first (minus π F w) u) :
    ∃ g : Y.Point R, diff redY y g = u ∧
      ∀ a : A, (∀ i, Cartier.field Y (q.lift i) a = 0) → ∀ h : Y.Point R, (h*g).eval a = h.eval a := by
  obtain ⟨g,hg,hg'⟩ := q.product redY hπ hu Finset.univ
  exact ⟨g,LinearMap.ext (fun f => (hg f).trans (q.expansion hu f).symm),hg'⟩

end Frame

end PhaseTwo.ManuscriptOrbit.LieTranslation
