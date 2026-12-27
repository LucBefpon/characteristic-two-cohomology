import EvePairCoordinate
import EvePairGlue
import EvePairCover

/-!
# Effective descent along π and q into any locally ringed space

On each principal open supporting a pulled-back section, the scalar
equalizer gives a fraction over the base. We construct the corresponding
section and use the sheaf and stalk conditions to assemble the morphism.
There is no descent hypothesis on the target.
-/
namespace EvePair
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.OrbitOpen QuotAtlas
open TargetBridge TargetBridge.LRS
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K R S Y : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [TopologicalSpace Y]
    {P : LRS K Y} {U : Set R} {w : Test K U S} {f : Hom (Spec K S) P}

private theorem principal_near (W : Opens (zariski U)) (z : W) :
    ∃ r : R, r ∉ z.val.val.asIdeal ∧
      (∀ y : PrimeSpectrum R, r ∉ y.asIdeal → y ∈ zariski U) ∧
      ∀ y : zariski U, r ∉ y.val.asIdeal → y ∈ W := by
  have ho := (zariski U).isOpenEmbedding'.isOpenMap _ W.isOpen
  have hz : z.val.val ∈ Subtype.val '' (W : Set (zariski U)) := ⟨z.val,z.property,rfl⟩
  obtain ⟨_,⟨r,rfl⟩,m,h⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz ho
  refine ⟨r,m,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := h hy
    exact x.property
  intro y hy
  obtain ⟨x,hx,e⟩ := h (a := y.val) hy
  exact (show x = y from Subtype.ext e) ▸ hx

private theorem fraction_section (w : Test K U S) (W : Opens (zariski U))
    (a b : R) (hb : ∀ y : W, b ∉ y.val.val.asIdeal) :
    ∃ t : (openSpec K (zariski U)).obj W, ∀ x (m : (asMap w).pt x ∈ W),
      (show Localization.AtPrime x.asIdeal from
        (asMap w).map x ((openSpec K (zariski U)).germ m t)) * Chart.atCoord K x (w.val b) =
          Chart.atCoord K x (w.val a) := by
  let v : ∀ y : W, Localization.AtPrime y.val.val.asIdeal := fun y =>
    IsLocalization.mk' _ a (⟨b,hb y⟩ : y.val.val.asIdeal.primeCompl)
  have eq (y : W) : v y * Chart.atCoord K y.val.val b = Chart.atCoord K y.val.val a :=
    IsLocalization.mk'_spec _ a (⟨b,hb y⟩ : y.val.val.asIdeal.primeCompl)
  have hv : Fractions.Regular (Subtype.val : zariski U → PrimeSpectrum R) (U := W) v :=
    fun y => ⟨W,y.property,le_rfl,a,b,fun z => ⟨hb z,eq z⟩⟩
  refine ⟨⟨v,hv⟩,fun x m => ?_⟩
  let y : W := ⟨(asMap w).pt x,m⟩
  let d : Localization.AtPrime y.val.val.asIdeal →ₐ[K] Localization.AtPrime x.asIdeal :=
    (asMap w).map x
  have e (r : R) : d (Chart.atCoord K y.val.val r) = Chart.atCoord K x (w.val r) :=
    Spec.map_coord w.val x r
  change d (v y) * Chart.atCoord K x (w.val b) = _
  rw [←e,←e,←map_mul,eq]

section
variable (cover : ∀ {B : Type} [CommRing B] [Algebra K B] (p : Test K U B),
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (u : B →ₐ[K] T) (v : S →ₐ[K] T),
      Fppf u.toRingHom ∧ Cartesian w.val p.val u v)

include cover in
theorem Overlaps.local_section (h : Overlaps w f) {l : zariski U → Y} (hl : Continuous l)
    (e : ∀ x, l ((asMap w).pt x) = f.pt x)
    (V : Opens Y) (s : P.obj V) (z : preimage hl V) :
    ∃ W : Opens (zariski U), z.val ∈ W ∧ W ≤ preimage hl V ∧
      ∃ t : (openSpec K (zariski U)).obj W,
        ∀ x (m : (asMap w).pt x ∈ W) (n : f.pt x ∈ V),
          (asMap w).map x ((openSpec K (zariski U)).germ m t) = f.map x (P.germ n s) := by
  obtain ⟨r,hr,hU,hV⟩ := principal_near _ z
  let W : Opens (zariski U) :=
    ⟨Subtype.val ⁻¹' (basicOpen r : Set _),(basicOpen r).isOpen.preimage continuous_subtype_val⟩
  let p := IsScalarTower.toAlgHom K R (Localization.Away r)
  have un : IsUnit (p r) := IsLocalization.Away.algebraMap_isUnit r
  have hp : Covers p U := (covers_iff p U).mpr fun x =>
    hU _ fun hx => x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hx un)
  obtain ⟨T,_,_,u,v,hu,c⟩ := cover ⟨p,hp⟩
  have m (x : PrimeSpectrum S) (hx : w.val r ∉ x.asIdeal) : f.pt x ∈ V := by
    rw [←e]
    exact hV ((asMap w).pt x) hx
  obtain ⟨n,a,ha⟩ := h.fraction c hu V s m
  have hb (y : W) : r ^ n ∉ y.val.val.asIdeal :=
    fun h' => y.property (y.val.val.isPrime.mem_of_pow_mem n h')
  obtain ⟨t,ht⟩ := fraction_section w W a (r ^ n) hb
  refine ⟨W,hr,fun y => hV y,t,fun x hx hx' => ?_⟩
  have hunit : IsUnit (Chart.atCoord K x (w.val (r ^ n))) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ x.asIdeal _).mpr (hb ⟨_,hx⟩)
  exact hunit.mul_right_cancel ((ht x hx).trans (ha x hx hx').symm)

include cover in
theorem Overlaps.descend (h : Overlaps w f) (hf : FlatMap w.val) :
    ∃! i : Hom (openSpec K (zariski U)) P, i.comp (asMap w) = f := by
  have hs : Function.Surjective (asMap w).pt := by
    apply surjective_of_lifts
    intro E _ _ p
    obtain ⟨T,_,_,u,v,hu,c⟩ := cover p
    exact ⟨T,_,_,u,v,hu,c.square⟩
  have hi : ∀ x, Function.Injective ((asMap w).map x) := flat_stalk hf
  obtain ⟨l,hl,e⟩ := h.points hf hs
  apply descend_from_sections hs hi hl e
  intro V s
  exact glue_lifts hs hi hl e V s (h.local_section cover hl e V s)

end

theorem overlaps_of_factor (w : Test K U S) (i : Hom (openSpec K (zariski U)) P) :
    Overlaps w (i.comp (asMap w)) := by
  intro T _ _ u v he
  exact congrArg (Hom.comp i) ((asMap_push w u).trans
    ((congrArg asMap (show push u w = push v w from Subtype.ext he)).trans (asMap_push w v).symm))

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {j : R →ₐ[K] A} {hc : Covers j (charts j)} {J : G.SubgroupEquations}

/-- Descent for the marked projection, with the receiver arbitrary. -/
theorem quotient_descent (m : Homogeneous J (parameter G hc)) (F : Hom (Spec K A) P) :
    (∃! i : Hom (openSpec K (zariski (charts j))) P,
      i.comp (asMap (⟨j,hc⟩ : Test K (charts j) A)) = F) ↔
      Overlaps (⟨j,hc⟩ : Test K (charts j) A) F := by
  constructor
  · rintro ⟨i,rfl,_⟩
    exact overlaps_of_factor _ _
  exact fun h => h.descend (quotient_cover m) (flat_of_cover hc)

/-- Descent for the actual cover q of the open product, with the receiver
arbitrary. The relation can equivalently be tested by overlaps_iff_tensor. -/
theorem pair_descent (m : Homogeneous J (parameter G hc)) (H : Hom (Spec K (A ⊗[K] A)) P) :
    (∃! k : Hom (openSpec K (zariski (overGroup G (charts j)))) P,
      k.comp (asMap (genericPair G hc)) = H) ↔ Overlaps (genericPair G hc) H := by
  constructor
  · rintro ⟨k,rfl,_⟩
    exact overlaps_of_factor _ _
  exact fun h => h.descend (pair_cover m) (flat_tensor (flat_of_cover hc) A)

#print axioms Overlaps.local_section
#print axioms Overlaps.descend
#print axioms overlaps_of_factor
#print axioms quotient_descent
#print axioms pair_descent

end
end EvePair
