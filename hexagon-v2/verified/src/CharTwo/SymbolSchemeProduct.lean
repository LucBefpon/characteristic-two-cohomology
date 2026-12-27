import CharTwo.SymbolSchemePairs

/-!
# The given Borel is the product of the given torus and its radical

For every test algebra, each element in the supplied Borel admits a
unique factorization, using the original split torus coordinates and
any presentation of the intrinsic unipotent radical.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B E S : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [CommRing E] [Algebra K E]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {D : AffineGroup K B} {J : AffineGroup K E}
    {r : ℕ} {T : G.Torus r} {η : Lattice r} {H : Subgroup (G.Point K)}

theorem Torus.unique_product (h : H = T.half η) {x : G.Point S}
    (hx : x ∈ ((Hull.incl H).point (R := S)).range) :
    ∃! p : (Fin r → Sˣ) × (Hull.scheme (T.rising η)).Point S,
      T.splitMap.hom S p.1 * (Hull.incl (T.rising η)).point p.2 = x := by
  obtain ⟨b,rfl⟩ := hx
  obtain ⟨⟨t,y⟩,he⟩ := (Torus.schemeProjection_split h).surjective b
  change (torusInto h).point t * (risingInto h).point y = b at he
  refine ⟨(T.chartEquiv S t,y),?_,?_⟩
  · change (Hull.incl T.τ.range).point ((T.chartEquiv S).symm (T.chartEquiv S t)) * _ = _
    rw [MulEquiv.symm_apply_apply,←he,map_mul,torusInto_incl,risingInto_incl]
  rintro ⟨u,z⟩ e
  have hh : ((T.chartEquiv S).symm u,z) = (t,y) := by
    apply (schemeProjection_split h).injective
    apply Hull.point_inj H
    change (Hull.incl H).point ((torusInto h).point _ * (risingInto h).point z) =
      (Hull.incl H).point ((torusInto h).point t * (risingInto h).point y)
    rw [he,map_mul,torusInto_incl,risingInto_incl]
    exact e
  have hz : z = y := congrArg Prod.snd hh
  exact Prod.ext ((T.chartEquiv S).symm_apply_eq.mp (congrArg Prod.fst hh)) hz

namespace SplitMap
variable [CharP K 2] {f : G.SplitMap r} (red : G.Reductive) (hf : f.ClosedImmersion)
    (hm : f.Maximal) {j : D.Hom G} (hj : j.SchemeBorel)
    (hte : ∀ (S : Type) [CommRing S] [Algebra K S], (f.hom S).range ≤ (j.point (R := S)).range)
include red hf hm hj hte

theorem radical_exists :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra K E) (J : AffineGroup K E)
      (u : J.Hom D), u.UnipotentRadical := by
  let := hj.reduced
  obtain ⟨C,⟨hc,he⟩,_⟩ := hf.torus.existsUnique_opposite red (hf.maximal_iff.mp hm)
    hj.ground (hte K)
  let F : G.Flag := ⟨r,hf.torus,hf.maximal_iff.mp hm,_,C,hj.ground,hc,he⟩
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨u,hu,_⟩ := d.radical_exists red hj.closed rfl
  exact ⟨_,inferInstance,inferInstance,d.upperScheme,u,hu⟩

theorem borel_product {u : J.Hom D} (hu : u.UnipotentRadical)
    {x : G.Point S} (hx : x ∈ (j.point (R := S)).range) :
    ∃! p : (Fin r → Sˣ) × J.Point S, f.hom S p.1 * j.point (u.point p.2) = x := by
  let := hj.reduced
  obtain ⟨C,⟨hc,he⟩,_⟩ := hf.torus.existsUnique_opposite red (hf.maximal_iff.mp hm)
    hj.ground (hte K)
  let F : G.Flag := ⟨r,hf.torus,hf.maximal_iff.mp hm,_,C,hj.ground,hc,he⟩
  obtain ⟨d⟩ := F.data_exists red
  rw [hj.closed.point_range] at hx
  have hr := d.radical_range red hj.closed rfl hu (S := S)
  obtain ⟨⟨t,b⟩,hb,uniq⟩ := Torus.unique_product (d.halves red).1 hx
  obtain ⟨z,hz⟩ := hr.ge (show d.upperInclusion.point b ∈ _ from ⟨b,rfl⟩)
  change j.point (u.point z) = d.upperInclusion.point b at hz
  have ht : F.T.splitMap = f := hf.recover
  refine ⟨(t,z),?_,?_⟩
  · change f.hom S t * j.point (u.point z) = x
    rw [hz,←ht]
    exact hb
  rintro ⟨s,y⟩ hy
  obtain ⟨c,hc⟩ := hr.le (show (j.comp u).point y ∈ _ from ⟨y,rfl⟩)
  change d.upperInclusion.point c = j.point (u.point y) at hc
  have hh : (s,c) = (t,b) := uniq (s,c) (by
    change F.T.splitMap.hom S s * d.upperInclusion.point c = x
    rw [ht,hc]
    exact hy)
  have hs : s = t := congrArg Prod.fst hh
  have hcb : c = b := congrArg Prod.snd hh
  refine Prod.ext hs ?_
  change y = z
  apply hu.closed.injective
  apply hj.closed.injective
  exact hc.symm.trans ((congrArg d.upperInclusion.point hcb).trans hz.symm)

end SplitMap
end
end CharTwo.AffineGroup
