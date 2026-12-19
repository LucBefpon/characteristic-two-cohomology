import CharTwo.VertexSchemeHom
import CharTwo.SymbolIndexRetraction

/-!
# A morphism of group schemes retracting each Borel onto its torus

Regularity of the torus component on rational points extends this
projection uniquely to all test algebras. It is the identity on the
torus and kills the contracted subgroup.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] {G : AffineGroup K A}
    {B H J : Subgroup (G.Point K)}

namespace Hull

theorem along_member (h : H ≤ B) (x : H) :
    (along h).point (member H x.property) = member B (h x.property) :=
  point_inj B rfl

theorem map_trivial (F : (scheme H).Hom (scheme J))
    (hf : ∀ x : H, F.point (member H x.property) = 1) (g : (scheme H).Point S) :
    F.point g = 1 := by
  have he : F.point (scheme H).generic = 1 := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply equality_of_members
    intro x
    change (F.point (member H x.property)).eval a = _
    rw [hf,Point.one_eval,Point.one_eval,AlgHom.commutes]
  rw [←F.point_extend g,he,map_one]

theorem factor_in (F : (scheme B).Hom (scheme J))
    (hf : ∀ x : B, ((incl J).point (F.point (member B x.property)))⁻¹*x.val ∈ H)
    (g : (scheme B).Point S) :
    InSubgroup H (((incl J).point (F.point g))⁻¹ * (incl B).point g) := by
  let P := (incl J).comp F
  let z := (P.point (scheme B).generic)⁻¹ * (incl B).point (scheme B).generic
  have hz : InSubgroup H z := by
    intro a ha
    apply equality_of_members
    intro x
    rw [map_zero]
    change (Point.extend (member B x.property).eval z).eval a = 0
    rw [show z = _ from rfl,map_mul,map_inv,P.point_extend,(incl B).point_extend,incl_member]
    exact ha _ (hf x)
  have e := hz.extend g.eval
  rw [show z = _ from rfl,map_mul,map_inv,P.point_extend,(incl B).point_extend] at e
  exact e

end Hull

namespace Torus
variable [IsAlgClosed K] [Algebra.FiniteType K A] {r : ℕ} {T : G.Torus r}
    {η : Lattice r} (h : B = T.half η)

def componentMap : B →* T.τ.range :=
  T.τ.rangeRestrict.comp (projection h)

omit [Algebra.FiniteType K A] in
theorem componentMap_regular :
    ∀ a : A, ∃ z : A, ∀ x : B, x.val.eval z = (componentMap h x).val.eval a :=
  fun a => ⟨T.diagonal_split.proj 0 a,fun x => projection_function h x a⟩

theorem projection_exists :
    ∃! P : (Hull.scheme B).Hom (Hull.scheme T.τ.range), ∀ x : B,
      (Hull.incl T.τ.range).point (P.point (Hull.member B x.property)) = T.τ (projection h x) :=
  Hull.regular_map (componentMap h) (componentMap_regular h) (by rw [h];exact T.half_closed _)

def schemeProjection : (Hull.scheme B).Hom (Hull.scheme T.τ.range) :=
  (projection_exists h).choose

theorem schemeProjection_ground (x : B) :
    (Hull.incl T.τ.range).point ((schemeProjection h).point (Hull.member B x.property)) =
      T.τ (projection h x) :=
  (projection_exists h).choose_spec.1 x

theorem projection_torus (ht : T.τ.range ≤ B) (t : (Hull.scheme T.τ.range).Point S) :
    (schemeProjection h).point ((Hull.along ht).point t) = t := by
  have e : (schemeProjection h).comp (Hull.along ht) = Hom.id _ := by
    apply Hull.hom_ext
    intro x
    obtain ⟨s,hs⟩ := x.property
    let b : B := ⟨x.val,ht x.property⟩
    have he : projection h b = s := projection_apply h b s (T.rising η).one_mem
      (by rw [mul_one];exact hs)
    apply Hull.point_inj T.τ.range
    change (Hull.incl T.τ.range).point ((schemeProjection h).point
      ((Hull.along ht).point (Hull.member T.τ.range x.property))) = x.val
    rw [Hull.along_member]
    exact (schemeProjection_ground h b).trans ((congrArg T.τ he).trans hs)
  exact congrArg (fun f => Hom.point f t) e

theorem projection_rising (hu : T.rising η ≤ B) (u : (Hull.scheme (T.rising η)).Point S) :
    (schemeProjection h).point ((Hull.along hu).point u) = 1 := by
  refine Hull.map_trivial ((schemeProjection h).comp (Hull.along hu)) (fun x => ?_) u
  apply Hull.point_inj T.τ.range
  change (Hull.incl T.τ.range).point ((schemeProjection h).point
    ((Hull.along hu).point (Hull.member _ x.property))) = _
  rw [Hull.along_member,map_one]
  let b : B := ⟨x.val,hu x.property⟩
  exact (schemeProjection_ground h b).trans (by
    rw [(projection_kernel h b).mpr x.property,map_one])

theorem projection_part (x : (Hull.scheme B).Point S) :
    InSubgroup (T.rising η) (((Hull.incl T.τ.range).point ((schemeProjection h).point x))⁻¹ *
      (Hull.incl B).point x) := by
  apply Hull.factor_in
  intro b
  obtain ⟨u,hu,he⟩ := projection_spec h b
  rw [schemeProjection_ground h b,←he,inv_mul_cancel_left]
  exact hu

end Torus
end
end CharTwo.AffineGroup
