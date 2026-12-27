import EvePairBaseChange
import QuotAtlasProductPull

/-!
# The quotient and the universal pair detect locally ringed maps

For every test of W × G the same fppf algebra that lifts the first
coordinate represents the pullback of q. The second coordinate is retained
by base change. The resulting prime lifts and flatness on germs suffice for
cancellation into arbitrary targets.
-/
namespace EvePair
open PrimeSpectrum CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen QuotAtlas
open TargetBridge TargetBridge.LRS
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K R A S T Y : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {j : R →ₐ[K] A} {hc : Covers j (charts j)}
    {J : G.SubgroupEquations} [TopologicalSpace Y]

/-- If the inner square and the outer rectangle are pullbacks of affine
schemes, the pullback on the remaining side uses the very same algebra T. -/
theorem pullback_side {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {k : R →ₐ[K] B} {u : B →ₐ[K] C} {v : A →ₐ[K] C} {p : B →ₐ[K] S}
    {a : S →ₐ[K] T} {b : A →ₐ[K] T}
    (h : Cartesian j k u v) (d : Cartesian j (p.comp k) a b) :
    ∃ c : C →ₐ[K] T, Cartesian u p a c ∧ c.comp v = b := by
  obtain ⟨c,⟨hc,hd⟩,_⟩ := h.lift (a.comp p) b d.square
  refine ⟨c,⟨hc.symm,?_⟩,hd⟩
  intro W _ _ l r he
  have e : l.comp (p.comp k) = (r.comp v).comp j := by
    rw [←AlgHom.comp_assoc,he,AlgHom.comp_assoc,h.square,AlgHom.comp_assoc]
  obtain ⟨f,⟨hf,hf'⟩,uniq⟩ := d.lift l (r.comp v) e
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · apply (h.lift (l.comp p) (r.comp v) e).unique _ ⟨he.symm,rfl⟩
    exact ⟨by rw [AlgHom.comp_assoc,hc,←AlgHom.comp_assoc,hf],
      by rw [AlgHom.comp_assoc,hd,hf']⟩
  rintro g ⟨hg,hg'⟩
  exact uniq g ⟨hg,by rw [←hd,←AlgHom.comp_assoc,hg']⟩

/-- The supplied homogeneous cover gives the affine pullback at a test
of W, with the marked map j as the coordinate map. -/
theorem quotient_cover (m : Homogeneous J (parameter G hc)) (p : Test K (charts j) S) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (u : S →ₐ[K] T) (v : A →ₐ[K] T),
      Fppf u.toRingHom ∧ Cartesian j p.val u v := by
  obtain ⟨T,_,_,u,x,hu,hx,h⟩ := m.cover p
  refine ⟨T,_,_,u,x.eval,hu,⟨congrArg Subtype.val hx,?_⟩⟩
  intro W _ _ l r e
  obtain ⟨f,⟨hf,hf'⟩,uniq⟩ := h l ⟨r⟩ (Subtype.ext e)
  exact ⟨f,⟨hf,congrArg Point.eval hf'⟩,fun g hg => uniq g ⟨hg.1,Point.ext hg.2⟩⟩

/-- Every affine pullback of the universal pair is fppf. The map on the
product ring is the actual value of QuotAtlas.genericPair. -/
theorem pair_cover (m : Homogeneous J (parameter G hc))
    (p : Test K (overGroup G (charts j)) S) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T)
      (u : S →ₐ[K] T) (v : A ⊗[K] A →ₐ[K] T),
      Fppf u.toRingHom ∧ Cartesian (genericPair G hc).val p.val u v := by
  obtain ⟨T,_,_,u,w,hu,d⟩ := quotient_cover m (QuotAtlas.first p)
  obtain ⟨v,hv,_⟩ := pullback_side (p := p.val) (tensor_cartesian j A) d
  exact ⟨T,_,_,u,v,hu,hv⟩

theorem quotient_surjective (m : Homogeneous J (parameter G hc)) :
    Function.Surjective (asMap (⟨j,hc⟩ : Test K (charts j) A)).pt := by
  apply surjective_of_lifts
  intro L _ _ p
  obtain ⟨T,_,_,u,v,hu,hv⟩ := quotient_cover m p
  exact ⟨T,_,_,u,v,hu,hv.square⟩

theorem pair_surjective (m : Homogeneous J (parameter G hc)) :
    Function.Surjective (asMap (genericPair G hc)).pt := by
  apply surjective_of_lifts
  intro L _ _ p
  obtain ⟨T,_,_,u,v,hu,hv⟩ := pair_cover m p
  exact ⟨T,_,_,u,v,hu,hv.square⟩

theorem pair_stalk (G : AffineGroup K A) (hc : Covers j (charts j))
    (x : PrimeSpectrum (A ⊗[K] A)) :
    Function.Injective ((asMap (genericPair G hc)).map x) :=
  flat_stalk (flat_tensor (flat_of_cover hc) A) x

/-- Equality over the marked quotient arrow detects equality on W. -/
theorem quotient_detects_maps (m : Homogeneous J (parameter G hc)) (P : LRS K Y) :
    Function.Injective (fun f : Hom (openSpec K (zariski (charts j))) P =>
      f.comp (asMap (⟨j,hc⟩ : Test K (charts j) A))) :=
  cancel_stalk_cover _ (quotient_surjective m) (flat_stalk (flat_of_cover hc)) P

/-- Cancellation along q = π × 1 on actual maps, including their germ maps. -/
theorem pair_detects_maps (m : Homogeneous J (parameter G hc)) (P : LRS K Y) :
    Function.Injective (fun f : Hom (openSpec K (zariski (overGroup G (charts j)))) P =>
      f.comp (asMap (genericPair G hc))) :=
  cancel_stalk_cover _ (pair_surjective m) (pair_stalk G hc) P

#print axioms pullback_side
#print axioms quotient_cover
#print axioms pair_cover
#print axioms quotient_surjective
#print axioms pair_surjective
#print axioms pair_stalk
#print axioms quotient_detects_maps
#print axioms pair_detects_maps

end
end EvePair
