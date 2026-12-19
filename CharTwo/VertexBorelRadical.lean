import CharTwo.VertexRadicalFixed
import CharTwo.VertexSchemeBorelCharacter

/-!
# The smooth connected unipotent radical of a Borel

Every homomorphism from a unipotent group scheme to the Borel factors
uniquely through the contracted subgroup. The source of this stronger
universal property may be nonreduced. Characters on it are trivial
by applying the fixed-vector property to their one-dimensional
representations. No detection by field points is used for this source.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A C E S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing C] [Algebra K C] [CommRing E] [Algebra K E]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {D : AffineGroup K C}
    {J : AffineGroup K E}

theorem NaturalCharacter.groupLike_universal (χ : G.NaturalCharacter) :
    G.GroupLike χ.coordinate := by
  constructor
  · have e := χ.evaluate (1 : G.Point K)
    rw [map_one,Units.val_one,Point.one_eval,Algebra.algebraMap_self_apply] at e
    exact e.symm
  let x : G.Point (A ⊗[K] A) := ⟨includeLeft⟩
  let y : G.Point (A ⊗[K] A) := ⟨includeRight⟩
  have h (a : A) : (x*y).eval a = G.Δ a := by
    rw [Point.mul_eval]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => rw [map_add,ht,hr]
    | tmul a b =>
      rw [productMap_apply_tmul]
      change (a ⊗ₜ[K] (1 : A)) * ((1 : A) ⊗ₜ[K] b) = _
      rw [tmul_mul_tmul,mul_one,one_mul]
  rw [←h,←χ.evaluate,map_mul,Units.val_mul,χ.evaluate,χ.evaluate]
  change (χ.coordinate ⊗ₜ[K] (1 : A)) * ((1 : A) ⊗ₜ[K] χ.coordinate) = _
  rw [tmul_mul_tmul,mul_one,one_mul]

def GroupLike.line {c : A} (hc : G.GroupLike c) : G.Representation K where
  coact := (TensorProduct.mk K K A).flip c
  counit := by
    intro x
    change Bar.FiniteGroup.slice G.ε.toLinearMap (x ⊗ₜ[K] c) = x
    rw [Bar.FiniteGroup.slice_simple]
    change G.ε c • x = x
    rw [hc.one,one_smul]
  coassoc := by
    intro x
    change TensorProduct.map _ LinearMap.id (x ⊗ₜ[K] c) =
      (TensorProduct.assoc K K A A).symm (TensorProduct.map LinearMap.id G.Δ.toLinearMap
        (x ⊗ₜ[K] c))
    rw [TensorProduct.map_tmul,TensorProduct.map_tmul]
    change (x ⊗ₜ[K] c) ⊗ₜ[K] c = (TensorProduct.assoc K K A A).symm (x ⊗ₜ[K] G.Δ c)
    rw [hc.mul,TensorProduct.assoc_symm_tmul]

theorem FixedVectors.character (h : G.FixedVectors) (χ : G.NaturalCharacter) (g : G.Point S) :
    χ.hom S g = 1 := by
  obtain ⟨x,hx,he⟩ := h K χ.groupLike_universal.line
  change x ⊗ₜ[K] χ.coordinate = x ⊗ₜ[K] (1 : A) at he
  have e := congrArg (TensorProduct.lid K A) he
  rw [TensorProduct.lid_tmul,TensorProduct.lid_tmul] at e
  have hc := smul_right_injective A hx e
  exact Units.ext ((χ.evaluate g).trans (by rw [hc,map_one,Units.val_one]))

/-- The largest smooth connected normal unipotent closed subgroup
scheme, with containment expressed by unique factorization. -/
structure Hom.UnipotentRadical (f : D.Hom G) : Prop where
  closed : f.ClosedImmersion
  smooth : D.Smooth
  connected : D.SchemeConnected
  normal : f.SchemeNormal
  unipotent : D.FixedVectors
  greatest : ∀ {E : Type} [CommRing E] [Algebra K E] (J : AffineGroup K E) (g : J.Hom G),
    g.ClosedImmersion → J.Smooth → J.SchemeConnected → g.SchemeNormal → J.FixedVectors →
      ∃! p : J.Hom D, f.comp p = g

theorem Hom.UnipotentRadical.range_eq {f : D.Hom G} {g : J.Hom G} (hf : f.UnipotentRadical)
    (hg : g.UnipotentRadical) :
    (f.point (R := S)).range = (g.point (R := S)).range := by
  obtain ⟨p,hp,_⟩ := hf.greatest J g hg.closed hg.smooth hg.connected hg.normal hg.unipotent
  obtain ⟨q,hq,_⟩ := hg.greatest D f hf.closed hf.smooth hf.connected hf.normal hf.unipotent
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact ⟨q.point z,congrArg (fun k : D.Hom G => k.point z) hq⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨p.point z,congrArg (fun k : J.Hom G => k.point z) hp⟩

namespace Torus
variable {B : Subgroup (G.Point K)} {r : ℕ} {T : G.Torus r}
    {η : Lattice r} (h : B = T.half η)

theorem risingImmersion : (risingInto h).ClosedImmersion := by
  intro a
  obtain ⟨a,rfl⟩ := Hull.onto _ a
  exact ⟨Hull.π B a,rfl⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem risingFactor (g : D.Hom (Hull.scheme B)) (hu : D.FixedVectors) :
    ∃! p : D.Hom (Hull.scheme (T.rising η)), (risingInto h).comp p = g := by
  apply (risingImmersion h).factor
  exact (common_kernel h _).mpr fun χ => hu.character (χ.pullback g) D.generic

theorem risingFixed (T : G.Torus r) (η : Lattice r) : (Hull.scheme (T.rising η)).FixedVectors := by
  apply fixedVectors_of_unipotent (Hull.separating _)
  intro g _
  have e : (Hull.incl (T.rising η)).point g ∈ T.rising η := by
    exact (Hull.rational _ (T.rising_closed η)).le ⟨g,rfl⟩
  obtain ⟨n,hn⟩ := T.rising_unipotent e
  exact ⟨n,Hull.point_inj _ (by rw [map_pow,hn,map_one])⟩

theorem risingRadical : (risingInto h).UnipotentRadical where
  closed := risingImmersion h
  smooth := Hull.smooth _ (T.rising_connected η)
  connected := (Hull.geometric _ (T.rising_connected η)).scheme
  normal := by
    intro S _ _
    rw [←schemeProjection_exact h]
    infer_instance
  unipotent := T.risingFixed η
  greatest _ g _ _ _ _ hu := risingFactor h g hu

/-- The same radical in any reduced presentation of the ambient
subgroup. The final equality identifies its map into G itself. -/
theorem radicalOfClosed {f : D.Hom G} (hf : f.ClosedImmersion) (hd : D.separating)
    (he : (f.point (R := K)).range = T.half η) :
    ∃ w : (Hull.scheme (T.rising η)).Hom D, w.UnipotentRadical ∧
      f.comp w = Hull.incl (T.rising η) := by
  obtain ⟨p,q,_,hq,hqp,hpq⟩ := hf.isomorphic_hull hd
  let U := risingInto he
  let w := q.comp U
  have hU : U.UnipotentRadical := risingRadical he
  have hw : w.ClosedImmersion := by
    intro a
    obtain ⟨b,rfl⟩ := hU.closed a
    refine ⟨p.pull b,congrArg U.pull ?_⟩
    exact congrArg (fun l => Hom.pull l b) hpq
  have e (S : Type) [CommRing S] [Algebra K S] (x : D.Point S) :
      q.point (p.point x) = x := congrArg (fun l => Hom.point l x) hqp
  refine ⟨w,⟨hw,hU.smooth,hU.connected,?_,hU.unipotent,?_⟩,?_⟩
  · intro S _ _
    change ((q.point (R := S)).comp U.point).range.Normal
    rw [MonoidHom.range_comp]
    exact (hU.normal S).map _ fun x => ⟨p.point x,e _ _⟩
  · intro E _ _ J g _ _ _ _ hu
    obtain ⟨l,hl,_⟩ := risingFactor he (p.comp g) hu
    apply hw.factor
    refine ⟨l.point J.generic,?_⟩
    change q.point ((U.comp l).point J.generic) = _
    rw [show U.comp l = _ from hl]
    exact e E (g.point J.generic)
  change (f.comp q).comp U = _
  rw [hq]
  rfl

theorem radicalOfClosed_range {f : D.Hom G} (hf : f.ClosedImmersion) (hd : D.separating)
    (he : (f.point (R := K)).range = T.half η) {u : J.Hom D} (hu : u.UnipotentRadical) :
    ((f.comp u).point (R := S)).range = ((Hull.incl (T.rising η)).point (R := S)).range := by
  obtain ⟨w,hw,hw'⟩ := radicalOfClosed hf hd he
  rw [←hw']
  change ((f.point (R := S)).comp u.point).range = ((f.point (R := S)).comp w.point).range
  rw [MonoidHom.range_comp,MonoidHom.range_comp,hu.range_eq hw]

end Torus
end
end CharTwo.AffineGroup
