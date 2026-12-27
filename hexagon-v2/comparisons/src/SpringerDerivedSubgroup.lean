import SpringerDerivedTorus
import SpringerSmoothMaps
import PhaseTwo.CommExtension

/-!
# The release's scheme commutator ideal over a positive-characteristic field

Work with any closed immersion with this exact kernel. The first result
constructs its subgroup equations. No redefinition of either the ideal
or the manuscript's cover predicate is used.
-/
noncomputable section
namespace SpringerDerivedSubgroup
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.ManuscriptSpringer _root_.PhaseTwo.ManuscriptDetect
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 130000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {Y : AffineGroup K C}
    {j : H.Hom G} {p : ℕ}

theorem equations [Algebra.FiniteType K A] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hs : SmoothConnected G) : ∃ U : G.SubgroupEquations, U.ideal = Commutator.ideal G := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := (hs.extend L).domain p
  let U : G.SubgroupEquations := {
    ideal := Commutator.ideal G
    points R _ _ := ((Hull.incl (_root_.commutator ((G.extendField L).Point L))).point
      (R := L ⊗[K] R)).range.comap (Commutator.pointHom L)
    test _ _ _ := Commutator.test_at L (G.extendField L).separating_of_reduced }
  exact ⟨U,rfl⟩

theorem connected (hc : G.Connected (Set.univ : Set (G.Point K))) :
    G.Connected (_root_.commutator (G.Point K) : Set (G.Point K)) := by
  rw [_root_.commutator_def,Subgroup.commutator_def]
  apply Hull.connected_generate
  rintro _ ⟨x,_,y,_,rfl⟩
  let q : G.Point A := ⁅G.generic,base A y⁆
  have e (a : G.Point K) : Point.extend a.eval q = ⁅a,y⁆ := by
    rw [show q = ⁅G.generic,base A y⁆ from rfl,map_commutatorElement,extend_generic,extend_base]
    rfl
  refine ⟨_,Hull.connected_image hc q,⟨1,Set.mem_univ _,(e 1).trans (by simp)⟩,
    ⟨x,Set.mem_univ _,e x⟩,?_⟩
  rintro _ ⟨a,_,rfl⟩
  exact Subgroup.subset_closure ⟨a,Subgroup.mem_top _,y,Subgroup.mem_top _,(e a).symm⟩

variable (hj : j.ClosedImmersion) (he : RingHom.ker j.pull.toRingHom = Commutator.ideal G)
include hj he

theorem contains (S : Type) [CommRing S] [Algebra K S] :
    _root_.commutator (G.Point S) ≤ (j.point (R := S)).range := by
  intro x hx
  rw [hj.points,he]
  exact fun _ ha => Commutator.mem.mp ha S x hx

omit hj in
theorem universal {u : Y.Hom G} (hu : u.ClosedImmersion)
    (hh : ∀ (S : Type) [CommRing S] [Algebra K S],
      _root_.commutator (G.Point S) ≤ (u.point (R := S)).range) :
    ∃! f : H.Hom Y, u.comp f = j := by
  apply hu.factor
  rw [hu.points]
  change RingHom.ker u.pull.toRingHom ≤ RingHom.ker j.pull.toRingHom
  rw [he]
  intro a ha
  rw [Commutator.mem]
  exact fun S _ _ x hx => (hu.points x).mp (hh S hx) ha

theorem scalar_criterion (L : Type) [Field L] [Algebra K L] (S : Type)
    [CommRing S] [Algebra L S] (x : (G.extendField L).Point S) :
    x ∈ ((j.scalarExtension L).point (R := S)).range ↔
    Commutator.ideal (G.extendField L) ≤ RingHom.ker x.eval.toRingHom := by
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [←Commutator.ideal_extend,Ideal.map_le_iff_le_comap,←he]
  change _ ↔ RingHom.ker j.pull.toRingHom ≤ RingHom.ker (G.restrictPoint L S x).eval.toRingHom
  rw [←hj.points]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(j.scalarExtension_point L y).symm⟩
  rintro ⟨y,hy⟩
  refine ⟨(H.restrictPoint L S).symm y,(G.restrictPoint L S).injective ?_⟩
  rw [j.scalarExtension_point L,MulEquiv.apply_symm_apply,hy]

variable [Algebra.FiniteType K A] [Fact p.Prime] [CharP K p]
    (h : ConnectedReductive p G)
include h

theorem hull (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] :
    ∃ e : (Hull.scheme (_root_.commutator ((G.extendField L).Point L))).Isomorphism
        (H.extendField L),
      (j.scalarExtension L).comp e.hom =
        Hull.incl (_root_.commutator ((G.extendField L).Point L)) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := (h.group.extend L).domain p
  let T := _root_.commutator ((G.extendField L).Point L)
  have ht : (Hull.incl T).ClosedImmersion := Hull.onto T
  obtain ⟨u,v,hu,_,hl,hr⟩ := ht.unique_of_range (ABReview.closed_scalar L hj) (by
    intro S _ _
    apply Subgroup.ext
    intro x
    rw [Hull.points,scalar_criterion hj he,
      Commutator.ideal_hull (G.extendField L).separating_of_reduced]
    rfl)
  exact ⟨⟨u,v,hl,hr⟩,hu⟩

theorem domain (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] : IsDomain (L ⊗[K] B) := by
  let T := _root_.commutator ((G.extendField L).Point L)
  let := Hull.domain T (connected ((h.group.extend L).connected L))
  obtain ⟨e,_⟩ := hull hj he h L
  exact Function.Injective.isDomain _ e.coordinates.injective

theorem image (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] :
    DerivedImage (j.scalarExtension L) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let hs := h.group.extend L
  let := hs.domain p
  obtain ⟨_,_,g⟩ := ManuscriptOpposition.geometry hs (h.radical L)
  apply CrossSection.image_torus p hs g
  apply Subgroup.ext
  intro x
  rw [scalar_criterion hj he,Commutator.ideal_hull (G.extendField L).separating_of_reduced]
  conv_rhs => rw [←SpringerDerivedTorus.derived_range g]
  have hh := Hull.points (_root_.commutator ((G.extendField L).Point L)) x
  exact hh.symm

#print axioms equations
#print axioms connected
#print axioms universal
#print axioms scalar_criterion
#print axioms domain
#print axioms image
end SpringerDerivedSubgroup
