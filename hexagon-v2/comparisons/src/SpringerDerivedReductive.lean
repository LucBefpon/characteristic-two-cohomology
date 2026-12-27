import SpringerDerivedSubgroup
import SpringerGroundComparison

/-!
# Reductivity and perfectness of the actual scheme commutator

A normal subgroup of the derived group is normal in the ambient group
by the product with the centre. For the radical test we use the closed
immersion and the geometric connectedness of the image.
-/
noncomputable section
namespace SpringerDerivedReductive
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.ManuscriptSpringer _root_.PhaseTwo.ManuscriptDetect
open _root_.PhaseTwo.ManuscriptPicard.Unipotent _root_.PhaseTwo.DerivedCover
open SpringerDerivedSubgroup
open _root_.PhaseTwo.Rep
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 130000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {Y : AffineGroup K C}
    {j : H.Hom G} {ρ : Y.Hom H} {p : ℕ}

theorem radical [IsAlgClosed K] [Algebra.FiniteType K B]
    (rad : Radical p G) (hj : j.ClosedImmersion)
    (prod : (j.point (R := K)).range ⊔ Subgroup.center (G.Point K) = ⊤) : Radical p H := by
  intro S hn he hc hu
  have normal : (S.map (j.point (R := K))).Normal := by
    constructor
    rintro _ ⟨y,hy,rfl⟩ g
    obtain ⟨_,⟨x,rfl⟩,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show g ∈ (j.point (R := K)).range ⊔ Subgroup.center (G.Point K) by
        rw [prod]; exact Subgroup.mem_top _)
    rw [mul_inv_rev,mul_assoc (j.point x) z,← Subgroup.mem_center_iff.mp hz (j.point y),
      ←mul_assoc,←mul_assoc,mul_inv_cancel_right]
    exact ⟨_,hn.conj_mem y hy x,by rw [map_mul,map_mul,map_inv]⟩
  have he' : (j.comp (Hull.incl S)).ClosedImmersion := by
    intro a
    obtain ⟨b,rfl⟩ := Hull.onto S a
    obtain ⟨x,rfl⟩ := hj b
    exact ⟨x,rfl⟩
  have eq : ((j.comp (Hull.incl S)).point (R := K)).range = S.map (j.point (R := K)) := by
    change (j.point.comp ((Hull.incl S).point (R := K))).range = _
    rw [MonoidHom.range_comp,Hull.rational S he]
  have hclosed := he'.image_closed
  have hconn := (j.comp (Hull.incl S)).image_connected (Hull.geometric S hc K)
  rw [eq] at hclosed hconn
  have hs := rad _ normal hclosed hconn (by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := hu x hx
    exact ⟨n,by rw [←map_pow,hn,map_one]⟩)
  exact Subgroup.map_injective (f := j.point (R := K)) hj.injective
    (hs.trans (Subgroup.map_bot _).symm)

variable [Algebra.FiniteType K A] [Fact p.Prime] [CharP K p]
    (hj : j.ClosedImmersion) (he : RingHom.ker j.pull.toRingHom = Commutator.ideal G)
    (h : ConnectedReductive p G)
include hj he h

theorem reductive : ConnectedReductive p H := by
  let := hj.finite_type
  have hs (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] : SmoothConnected (H.extendField L) := by
    let := charP_of_injective_algebraMap (algebraMap K L).injective p
    let := domain hj he h L
    exact SpringerSmoothMaps.smooth_connected p _
  refine ⟨⟨Smooth.descend (G := H) (hs (AlgebraicClosure K)).smooth,?_⟩,?_⟩
  · intro L _ _ _
    have hc := ((hs L).connected L).restrictPoint_image L
    rwa [Set.image_univ,(H.restrictPoint L L).surjective.range_eq] at hc
  intro L _ _ _
  have e := image hj he h L
  exact radical (h.radical L) (ABReview.closed_scalar L hj) (by rw [e.derived,e.product])

theorem perfect (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] :
    _root_.commutator ((H.extendField L).Point L) = ⊤ := by
  have e := image hj he h L
  exact perfect_image (j.scalarExtension L).point (ABReview.closed_scalar L hj).injective
    e.derived (by rw [e.derived,e.product])

theorem exists_cover (ho : p ≠ 2) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (_ : Algebra.FiniteType K C)
      (Y : AffineGroup K C) (ρ : Y.Hom H), SchemeCover ρ ∧
      SimplyConnected (Y.extendField (AlgebraicClosure K)) := by
  let := hj.finite_type
  let L := AlgebraicClosure K
  have ht := reductive hj he h
  exact SpringerGroundComparison.exists_scheme_cover ho (ht.group.extend L) (ht.radical L)
    (perfect hj he h L)

variable [Algebra.FiniteType K C]

theorem derived (ho : p ≠ 2) (hρ : SchemeCover ρ) : DerivedIsogeny p (j.comp ρ) := by
  let := hj.finite_type
  have hY : ConnectedReductive p Y := by
    refine ⟨⟨hρ.reductive.smooth,hρ.reductive.connected⟩,?_⟩
    intro L _ _ _
    exact SpringerCoverComparison.radical_up ((reductive hj he h).radical L)
      ((centralIsogeny_extension_iff L ρ).mpr hρ.isogeny)
  have hfin : ρ.pull.toRingHom.Finite := hρ.isogeny.finite
  have hf := hfin.comp (RingHom.Finite.of_surjective j.pull.toRingHom hj)
  refine (SpringerGroundComparison.derived_iff hY h (π := j.comp ρ) hf ?_ ?_ ho).mpr hρ.simply
  · intro R _ _ z hz
    apply hρ.isogeny.central R
    apply hj.injective
    rw [map_one]
    exact hz
  intro L _ _ _
  have hs := ((centralIsogeny_extension_iff L ρ).mpr hρ.isogeny).point_surjective
  rw [FrobeniusAction.scalar_comp,← (image hj he h L).derived]
  change (((j.scalarExtension L).point).comp ((ρ.scalarExtension L).point (R := L))).range = _
  rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr hs,Subgroup.map_top]

#print axioms radical
#print axioms reductive
#print axioms perfect
#print axioms exists_cover
#print axioms derived
end SpringerDerivedReductive
