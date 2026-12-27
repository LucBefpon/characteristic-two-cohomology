import EvePairCriterion
import EvePairSpecialize

/-!
# Starting instead with an arrow on G

A second single test on the subgroup algebra gives existence and
uniqueness of the equivariant map from the marked quotient. Equality
of the fibre with the subgroup characterizes monicity on affine tests.
None of these conclusions asserts openness of an arbitrary factor.
-/
namespace EvePair
open CharTwo CharTwo.OrbitOpen QuotAtlas TargetBridge TargetBridge.LRS
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R A S T Y D : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {hc : Covers j (charts j)} {J : G.SubgroupEquations}

local notation "W" => openSpec K (zariski (charts j))

/-- Existence of the actual equivariant factor over F amounts to two
equations, one on J and one on G × G, with no supplied map from W. -/
theorem equivariant_factor_iff (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j)
    (b : Binary P (Spec K A) M) (a : Hom M P) (F : Hom (Spec K A) P) :
    (∃! i : Hom W P,
      i.comp (asMap (⟨j,hc⟩ : Test K (charts j) A)) = F ∧ Equivariant X b a i) ↔
      F.comp (Spec.map (1 : G.Point J.Coord).eval) = F.comp (Spec.map J.π) ∧
      a.comp (b.pair (F.comp (Spec.map (representative G).eval)) (Spec.map (actor G).eval)) =
        F.comp (Spec.map ((actor G)⁻¹ * representative G).eval) := by
  constructor
  · rintro ⟨i,⟨rfl,hi⟩,_⟩
    refine ⟨(subgroup_test J _).mpr ?_,(equivariant_iff_pair m hj b a i).mp hi⟩
    intro S _ _ x hx
    have e := (m.fibers 1 x).mpr (by rw [inv_one,one_mul]; exact hx)
    exact overlaps_of_factor _ i _ _ (congrArg Subtype.val e)
  rintro ⟨hs,he⟩
  have h : Overlaps (⟨j,hc⟩ : Test K (charts j) A) F := by
    intro S _ _ u v e
    let x : G.Point S := ⟨u⟩
    let y : G.Point S := ⟨v⟩
    have p := (m.fibers x y).mp (Subtype.ext e)
    exact (fibre_at_one he x y).mpr ((subgroup_test J F).mp hs _ p)
  obtain ⟨i,hi,uniq⟩ := (quotient_descent m F).mpr h
  refine ⟨i,⟨hi,(equivariant_iff_pair m hj b a i).mpr ?_⟩,fun _ h' => uniq _ h'.1⟩
  rw [hi]
  exact he

private theorem push_equal {i : Hom W P} (u : S →ₐ[K] T) {p q : Test K (charts j) S}
    (e : i.comp (asMap p) = i.comp (asMap q)) :
    i.comp (asMap (push u p)) = i.comp (asMap (push u q)) := by
  rw [←asMap_push,←asMap_push]
  exact congrArg (fun g => Hom.comp g (Spec.map u)) e

/-- Compare two arbitrary affine tests by lifting them on a common cover.
No global representative for either affine test is assumed. -/
theorem mono_of_fibres (m : Homogeneous J (parameter G hc)) (i : Hom W P)
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] (x y : G.Point S),
      i.comp (asMap ((parameter G hc).app x)) = i.comp (asMap ((parameter G hc).app y)) →
        x⁻¹ * y ∈ J.points S) :
    Function.Injective (fun t : Hom (Spec K S) W => i.comp t) := by
  intro p q e
  obtain ⟨p,rfl⟩ := asMap_bijective.2 p
  obtain ⟨q,rfl⟩ := asMap_bijective.2 q
  obtain ⟨T,_,_,u,x,hu,hx,_⟩ := m.cover p
  obtain ⟨B,_,_,v,y,hv,hy,_⟩ := m.cover (push u q)
  let x' := AffineGroup.Point.extend v x
  have l : push v (push u p) = (parameter G hc).app x' :=
    (congrArg (push v) hx).trans ((parameter G hc).nat v x)
  change push v (push u q) = (parameter G hc).app y at hy
  have e' := push_equal v (push_equal u e)
  rw [l,hy] at e'
  apply congrArg asMap
  apply (represented K (charts j)).injective u hu
  apply (represented K (charts j)).injective v hv
  exact l.trans (((m.fibers x' y).mpr (h x' y e')).trans hy.symm)

theorem mono_iff_identity_fibre (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j)
    {b : Binary P (Spec K A) M} {a : Hom M P} {i : Hom W P}
    (he : Equivariant X b a i) :
    (∀ (S : Type) [CommRing S] [Algebra K S],
      Function.Injective (fun t : Hom (Spec K S) W => i.comp t)) ↔
    let F := i.comp (asMap (⟨j,hc⟩ : Test K (charts j) A))
    ∀ {S : Type} [CommRing S] [Algebra K S] (x : G.Point S),
      F.comp (Spec.map (1 : G.Point S).eval) = F.comp (Spec.map x.eval) ↔ x ∈ J.points S := by
  constructor
  · intro h F S _ _ x
    have e := m.fibers 1 x
    rw [inv_one,one_mul] at e
    rw [←e]
    constructor
    · intro hx
      apply asMap_bijective.1
      apply h S
      rw [parameter_map,parameter_map]
      exact hx
    intro hx
    exact overlaps_of_factor _ i _ _ (congrArg Subtype.val hx)
  intro h S _ _
  apply mono_of_fibres m i
  intro T _ _ x y e
  rw [parameter_map,parameter_map] at e
  exact (h _).mp ((fibre_at_one ((equivariant_iff_pair m hj b a i).mp he) x y).mp e)

#print axioms equivariant_factor_iff
#print axioms mono_of_fibres
#print axioms mono_iff_identity_fibre

end
end EvePair
