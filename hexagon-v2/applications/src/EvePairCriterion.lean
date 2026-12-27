import EvePairUniversal
import EvePairDescent

/-!
# The universal pair criterion without a supplied product arrow

The affine pairing of two pullbacks from the open product agrees on the
overlap of q by naturality. Descent constructs its unique lift. Cancellation
then gives its projections, and the one universal identity suffices for
the original action square.
-/
namespace EvePair
open CharTwo CharTwo.OrbitOpen QuotAtlas TargetBridge TargetBridge.LRS
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K R S A Y Z D : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace D]
    {P : LRS K Y} {Q : LRS K Z} {M : LRS K D}
    {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {hc : Covers j (charts j)} {J : G.SubgroupEquations}

theorem Overlaps.pair {U : Set R} {w : Test K U S}
    {f : Hom (Spec K S) P} {g : Hom (Spec K S) Q}
    (b : Binary P Q M) (hf : Overlaps w f) (hg : Overlaps w g) :
    Overlaps w (b.pair f g) := by
  intro T _ _ u v e
  rw [b.natural,b.natural,hf u v e,hg u v e]

local notation "W" => openSpec K (zariski (charts j))
local notation "L" => openSpec K (zariski (overGroup G (charts j)))

/-- A product tested on affine sources also has its universal property
with source W × G. Neither factor nor the product needs an affine atlas. -/
theorem product_on_open (m : Homogeneous J (parameter G hc))
    (b : Binary P Q M) (f : Hom L P) (g : Hom L Q) :
    ∃! k : Hom L M, b.fst.comp k = f ∧ b.snd.comp k = g := by
  let q := asMap (genericPair G hc)
  obtain ⟨k,hk,uniq⟩ := (pair_descent m (b.pair (f.comp q) (g.comp q))).mpr
    (Overlaps.pair b (overlaps_of_factor _ _) (overlaps_of_factor _ _))
  refine ⟨k,⟨pair_detects_maps m P ((congrArg (Hom.comp b.fst) hk).trans (b.left _ _)),
    pair_detects_maps m Q ((congrArg (Hom.comp b.snd) hk).trans (b.right _ _))⟩,?_⟩
  rintro k' ⟨l,r⟩
  apply uniq
  apply b.ext
  · exact (congrArg (fun t => Hom.comp t q) l).trans (b.left _ _).symm
  exact (congrArg (fun t => Hom.comp t q) r).trans (b.right _ _).symm

/-- The marked quotient data suffice. No supplied arrow W × G → M, action
laws, target charts, immersion hypothesis or function-field hypotheses. -/
theorem equivariant_iff_pair (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j)
    (b : Binary P (Spec K A) M) (a : Hom M P) (i : Hom W P) :
    Equivariant X b a i ↔
      let F := i.comp (asMap (⟨j,hc⟩ : Test K (charts j) A))
      let x := representative G
      let g := actor G
      a.comp (b.pair (F.comp (Spec.map x.eval)) (Spec.map g.eval)) =
        F.comp (Spec.map (g⁻¹ * x).eval) := by
  obtain ⟨k,⟨l,r⟩,_⟩ := product_on_open m b
    (i.comp (OpenProduct.fst G (charts j))) (OpenProduct.snd G (charts j))
  exact equivariant_iff_universal_pair m hj l r a

/-- The reverse of the released target_test, including the non-affine
product arrow and the square as maps of locally ringed spaces. -/
theorem equivariant_iff_tests (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j)
    (b : Binary P (Spec K A) M) (a : Hom M P) (i : Hom W P) :
    Equivariant X b a i ↔
      ∀ {B : Type} [CommRing B] [Algebra K B] (p : Test K (charts j) B) (g : G.Point B),
        a.comp (b.pair (i.comp (asMap p)) (Spec.map g.eval)) =
          i.comp (asMap (m.act g⁻¹ p)) := by
  refine ⟨fun e _ _ _ p g => OpenProduct.target_test m hj e p g,fun h => ?_⟩
  apply (equivariant_iff_pair m hj b a i).mpr
  have e := h ((parameter G hc).app (representative G)) (actor G)
  rw [m.act_map,parameter_map,parameter_map] at e
  exact e

#print axioms Overlaps.pair
#print axioms product_on_open
#print axioms equivariant_iff_pair
#print axioms equivariant_iff_tests

end
end EvePair
