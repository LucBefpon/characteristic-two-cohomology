import PhaseTwo.ManuscriptOrbitSmoothInvariants

/-!
# Root coordinates in an orthogonal system

The infinitesimal action on a root coordinate is through the
corresponding torus differential. Opposite coordinates therefore
have invariant product. When the root is even its coordinate itself
is invariant.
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

namespace Axes
variable (P : Axes d) (h : Orthogonal d)

theorem coor_toral (i : d.signedRoots) {u : G.lie} (hu : u ∈ subgroupLie F.T.τ.range)
    (x : G.lie) :
    P.coor i (G.model.ad u x) = F.T.dChar i.val u * P.coor i x := by
  have he := d.weightProj_ad (F.T.tangent_weight_zero hu) i.val x
  rw [zero_add,P.projected,P.projected,map_smul,F.T.tangent_ad hu (d.signedVector_weight i),
    smul_smul,mul_comm] at he
  exact smul_left_injective K (d.signedVector_ne i) he

include h in
theorem coor_bracket (i j k : d.signedRoots) :
    P.coor i (G.model.ad (d.signedVector j) (d.signedVector k)) = 0 := by
  rcases P.brackets h j k with hz | ⟨a,ha,c,he⟩
  · rw [hz,map_zero]
  rw [he,map_smul,P.coor_other _ (F.T.tangent_weight_zero (P.roots.root _ ha).coroot_mem)
    (d.signedRoot_ne i),smul_zero]

include h in
theorem coor_null (i j : d.signedRoots) (x : Null G) :
    P.coor i (G.model.ad (d.signedVector j) x.val) = 0 := by
  rw [P.expand x.val,map_add,map_add,G.model.ad_symm _ (d.weightProj 0 x.val),
    P.coor_toral i (P.toral x.val),map_sum,map_sum]
  have hz : F.T.dChar i.val (d.weightProj 0 x.val) = 0 := P.toral_on_root h x i.property
  rw [hz,zero_mul,zero_add]
  exact Finset.sum_eq_zero fun k _ => by rw [map_smul,map_smul,P.coor_bracket h,smul_zero]

include h in
theorem coor_ad (i : d.signedRoots) (x : Null G) (v : G.lie) :
    P.coor i (G.model.ad x.val v) = toralCoord d i.val v * P.coor i x.val := by
  conv_lhs => rw [P.expand v,map_add,map_add,G.model.ad_symm _ (d.weightProj 0 v),
    P.coor_toral i (P.toral v),map_sum,map_sum]
  rw [Finset.sum_eq_zero,add_zero]
  · rfl
  intro j _
  rw [map_smul,map_smul,G.model.ad_symm,P.coor_null h,smul_zero]

include h in
theorem product_invariant (red : G.Reductive) {i j : d.signedRoots} (hj : j.val = -i.val) :
    lin G (P.coor i) * lin G (P.coor j) ∈ Set.range (evalExt red) := by
  rw [invariant_iff]
  intro v
  apply Ground.cone_ext
  intro x
  change ev x _ = ev x 0
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
    deriv_lin red,deriv_lin red,P.coor_ad h,P.coor_ad h,ev_lin,ev_lin,map_zero,
    hj,toralCoord,toralCoord,LinearMap.comp_apply,LinearMap.comp_apply,
    F.T.dChar_neg (P.toral v)]
  ring

theorem coor_invariant (red : G.Reductive) (he : RootsEven d) (i : d.signedRoots) :
    lin G (P.coor i) ∈ Set.range (evalExt red) := by
  apply (linear_iff red _).mpr
  intro x v
  have hh : ∃ u, i.val = (2 : ℤ) • u := by
    rcases (d.mem_signedRoots _).mp i.property with hi | hi
    · exact he _ hi
    obtain ⟨u,hu⟩ := he _ hi
    exact ⟨-u,by rw [smul_neg,← hu,neg_neg]⟩
  obtain ⟨u,hu⟩ := hh
  rw [P.coor_ad (he.orthogonal red),toralCoord,LinearMap.comp_apply,hu,two_zsmul,
    F.T.dChar_add (P.toral v),CharTwo.add_self_eq_zero,zero_mul]

end Axes

end PhaseTwo.ManuscriptOrbit.Smooth
