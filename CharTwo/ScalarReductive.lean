import CharTwo.ScalarGeometry

/-!
# Reductivity under scalar extension

The formal lifting property restricts and extends between the two
fields by adjunction. On geometric points the restriction bijection
is a group isomorphism preserving the Zariski topology, so connectedness
and triviality of the unipotent radical persist.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    (L : Type) [Field L] [Algebra K L]

theorem Smooth.extendField (s : G.Smooth) : (G.extendField L).Smooth := by
  intro R S _ _ _ _ p hp hn f
  let : Algebra K R := Algebra.compHom R (algebraMap K L)
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨g,hg⟩ := s (p.restrictScalars K) hp hn (Scalar.restrict L f)
  refine ⟨Scalar.extend L g, Scalar.ext L fun a => ?_⟩
  rw [AlgHom.comp_apply,Scalar.extend_one]
  exact DFunLike.congr_fun hg a

theorem GeometricallyConnected.extendField (hc : G.GeometricallyConnected) :
    (G.extendField L).GeometricallyConnected := by
  intro M _ _ _
  let : Algebra K M := Algebra.compHom M (algebraMap K L)
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h := (hc M).restrictPoint_symm_image L
  rwa [Set.image_univ,(G.restrictPoint L M).symm.surjective.range_eq] at h

theorem TrivialRadical.extendField (ht : G.TrivialRadical) :
    (G.extendField L).TrivialRadical := by
  intro M _ _ _ U hn hU hc hu
  let : Algebra K M := Algebra.compHom M (algebraMap K L)
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := G.restrictPoint L M
  have he : U.map f.toMonoidHom = ⊥ := by
    apply ht M (U.map f.toMonoidHom) (hn.map f.toMonoidHom f.surjective) (hU.restrictPoint_image L) (hc.restrictPoint_image L)
    rintro _ ⟨u,hm,rfl⟩
    obtain ⟨n,h⟩ := hu u hm
    exact ⟨n,by rw [← map_pow,h,map_one]⟩
  exact Subgroup.map_injective (f := f.toMonoidHom) f.injective
    (he.trans (Subgroup.map_bot _).symm)

theorem Reductive.extendField (h : G.Reductive) : (G.extendField L).Reductive :=
  ⟨Smooth.extendField (G := G) L h.smooth,GeometricallyConnected.extendField L h.connected,TrivialRadical.extendField L h.radical⟩

end
end CharTwo.AffineGroup
