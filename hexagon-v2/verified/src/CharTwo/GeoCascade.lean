import CharTwo.GeoFamily
import CharTwo.ScalarTransport

/-!
# Transport of the dense cascade orbits

Combining the common conjugation with the group point indexing the
orbit gives a specialization of the generic family. Equality on
all original coordinates holds as a polynomial identity, so also
after extracting the velocity and evaluating at one.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}


open Polynomial CharTwo.Lattice
variable {L : Type} [Field L] [Algebra K L] [Algebra L R] [IsScalarTower K L R]
    {F : (G.extendField L).Flag} {d : F.Data} {a : F.P}
    {g : L →ₐ[K] R}


variable [Algebra.FiniteType K A] [IsAlgClosed L] [CharP L 2]
    {p : d.RootGroups} (h : p.Strong) (hs : p.RootSpaces) (hr : d.NoDouble)

omit [Algebra.FiniteType K A] in
theorem over_curve : (p.curve h).over L = p.path := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  change (p.path.eval b).map (algebraMap L L) = _
  rw [Algebra.algebraMap_self,Polynomial.map_id]

include hs hr

theorem Nearby.family [Nontrivial R] (hg : Nearby g) :
    ∃ (u : (G.extendField L).Point R) (z : d.cascade → R),
      aligned G g u p.path = Geometric.family p z := by
  obtain ⟨u,z,hz⟩ := hg.cascade hs hr
  refine ⟨u,z,?_⟩
  simp only [Flag.Data.RootGroups.path,map_list_prod,List.map_map,Function.comp_def,hz,Geometric.family]

theorem Nearby.orbit [Nontrivial R] (hg : Nearby g) (x : (G.extendField L).Point L) :
    ∃ (y : (G.extendField L).Point R) (z : d.cascade → R),
      transfer G (mapAlgHom g) ((p.curve h).conjugated x) = conjugated p z y := by
  obtain ⟨u,z,hz⟩ := hg.family hs hr
  refine ⟨transfer G g x * u⁻¹,z,?_⟩
  change transfer G (mapAlgHom g) (constant x * (p.curve h).over L * (constant x)⁻¹) = _
  rw [over_curve,map_mul,map_mul,map_inv,transfer_constant,conjugated,← hz,aligned_apply,
    map_mul,map_inv]
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]

theorem transportable [IsDomain (L ⊗[K] A)] :
    Scalar.Transportable (G := G) (p.curve h) := by
  intro S _ _ _ _ _ k hk x
  obtain ⟨y,z,hz⟩ := Nearby.orbit h hs hr (g := k) ⟨hk⟩ x
  obtain ⟨B,_,_,_,b,u,hu⟩ := specialize_family p h z y
  refine ⟨B,inferInstance,inferInstance,inferInstance,b,u,fun t => ?_⟩
  rw [hu,← hz,transfer_eval]


end
end CharTwo.Geometric

#print axioms CharTwo.Geometric.transportable
