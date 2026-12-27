import PhaseTwo.ManuscriptOrbitSmoothCone
import PhaseTwo.ManuscriptOrbitSmoothBrackets

/-!
# The extra invariant tangent direction at an odd root

For a root with nonzero torus differential, all invariant linear terms
vanish on the rank-one null vector E + F + H. The degree-two term on
that line detects the product of the two opposite coordinates. No
individual root line detects this product.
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


variable {a' : F.P}

omit [Algebra.FiniteType K A] in
theorem nonzero_character (F : G.Flag) {a : F.P}
    (ha : ¬ ∃ y : F.P, a = (2 : ℤ) • y) :
    ∃ t ∈ subgroupLie F.T.τ.range, F.T.dChar a t ≠ 0 := by
  by_contra! h
  apply ha
  apply twice K
  intro i
  let χ : F.P →+ K :=
    { toFun := fun b => (b i : K)
      map_zero' := by simp
      map_add' := by intro x y; simp }
  obtain ⟨t,ht,he⟩ := F.T.realizes_tangent χ
  exact (he a).symm.trans (h t ht)

theorem rank_one (r : d.Root a') (ha : a' ∈ d.roots) :
    G.rsq (r.minus.vector + r.plus.vector + r.corootTangent) = 0 := by
  rw [lie_rsq_add_ad,lie_rsq_add_ad,Parameter.vector_square,Parameter.vector_square,
    r.coroot_bracket ha,r.coroot_square,G.model.ad_symm _ r.corootTangent,map_add,
    r.coroot_self ha,r.coroot_action r.plus.vector_weight,(d.reflection _ ha).1,
    Int.cast_ofNat,CharTwo.two_eq_zero,zero_smul,zero_add,zero_add,CharTwo.twice K,
    zero_add]

theorem odd_linear (red : G.Reductive) (r : d.Root a') (ha : a' ∈ d.roots)
    (ho : ¬ ∃ y : F.P, a' = (2 : ℤ) • y) (f : G.FirstExt) :
    coeffAt (G := G) ⟨_,rank_one r ha⟩ 1 (evalExt red f) = 0 := by
  obtain ⟨t,ht,hn⟩ := nonzero_character F ho
  obtain ⟨l,hl,he⟩ := linear_part red f
  have hp := hl ⟨r.plus.vector,r.plus.vector_square⟩ t
  have hm := hl ⟨r.minus.vector,r.minus.vector_square⟩ t
  have hh := hl ⟨r.minus.vector,r.minus.vector_square⟩ r.plus.vector
  change l (G.model.ad r.plus.vector t) = 0 at hp
  change l (G.model.ad r.minus.vector t) = 0 at hm
  change l (G.model.ad r.minus.vector r.plus.vector) = 0 at hh
  rw [G.model.ad_symm,F.T.tangent_ad ht r.plus.vector_weight,map_smul,smul_eq_mul] at hp
  rw [G.model.ad_symm,F.T.tangent_ad ht r.minus.vector_weight,F.T.dChar_neg ht,
    map_smul,smul_eq_mul] at hm
  rw [r.coroot_bracket ha] at hh
  rw [he]
  change l (_ + _ + r.corootTangent) = 0
  rw [map_add,map_add,hh,(mul_eq_zero.mp hp).resolve_left hn,
    (mul_eq_zero.mp hm).resolve_left (neg_ne_zero.mpr hn),zero_add,zero_add]

namespace Axes
variable (P : Axes d) (red : G.Reductive)

theorem product_undetected {i j : d.signedRoots} (h : i ≠ j) {z : G.FirstExt}
    (hz : evalExt red z = lin G (P.coor i) * lin G (P.coor j)) (k : d.signedRoots) :
    (P.direction red k).val z = 0 := by
  unfold direction
  split
  · change coeffAt (P.axis k) 1 (evalExt red z) = 0
    rw [hz,(coeff_multiply _ _ _).1]
    change ev (G := G) ⟨0,G.local_rsq_zero⟩ _ * _ + ev (G := G) ⟨0,G.local_rsq_zero⟩ _ * _ = _
    simp only [ev_lin,map_zero,zero_mul,zero_add]
  change coeffAt (P.axis k) 2 (evalExt red z) = 0
  rw [hz,coeff_pair]
  change P.coor i (d.signedVector k) * P.coor j (d.signedVector k) = _
  rw [P.delta,P.delta]
  split
  · next he => rw [ite_eq_right (show j ≠ k from he ▸ h.symm),mul_zero]
  rw [zero_mul]

theorem rank_one_detects (ha : a' ∈ d.roots) (hne : a' ≠ -a') :
    let r := P.roots.root a' ha
    let i : d.signedRoots := ⟨a',positive_signed ha⟩
    let j : d.signedRoots := ⟨-a',negative_signed ha⟩
    coeffAt (G := G) ⟨_,rank_one r ha⟩ 2 (lin G (P.coor i) * lin G (P.coor j)) ≠ 0 := by
  intro r i j
  rw [coeff_pair]
  change P.coor i (_ + _ + r.corootTangent) * P.coor j (_ + _ + r.corootTangent) ≠ 0
  have ht := F.T.tangent_weight_zero r.coroot_mem
  rw [map_add,map_add,map_add,map_add,P.coor_other i ht (d.signedRoot_ne i),
    P.coor_other j ht (d.signedRoot_ne j),P.coor_other i r.minus.vector_weight hne,
    P.coor_other j r.plus.vector_weight hne.symm,zero_add,add_zero,add_zero,add_zero]
  exact mul_ne_zero (P.coor_ne i r.plus.vector_weight (P.spaces.plus_nonzero ha))
    (P.coor_ne j r.minus.vector_weight (P.spaces.minus_nonzero ha))

include P in
theorem roots_even (h : Orthogonal d)
    (hd : finrank K (tangentSpace (extMark red ⟨0,G.local_rsq_zero⟩)) = d.signedRoots.card) :
    RootsEven d := by
  intro a ha
  by_contra ho
  let i : d.signedRoots := ⟨a,positive_signed ha⟩
  let j : d.signedRoots := ⟨-a,negative_signed ha⟩
  have hne : a ≠ -a := fun he => P.rank.support.signed.asymmetric ha (by rw [← he]; exact ha)
  obtain ⟨z,hz⟩ := P.product_invariant h red (i := i) (j := j) rfl
  let r := P.roots.root a ha
  let x : Null G := ⟨_,rank_one r ha⟩
  have h' := (P.ext_bound red).2 hd z
    (P.product_undetected red (show i ≠ j from fun he => hne (congrArg Subtype.val he)) hz)
    (extSecond red x (odd_linear red r ha ho))
  change coeffAt x 2 (evalExt red z) = 0 at h'
  rw [hz] at h'
  exact P.rank_one_detects ha hne h'

end Axes

end PhaseTwo.ManuscriptOrbit.Smooth
