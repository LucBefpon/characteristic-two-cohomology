import PhaseTwo.HeightImage
import PhaseTwo.HeightSymbolsDegree

/-! # Extracting a lift at specified height and cohomological degree -/

namespace PhaseTwo.HeightBigraded
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi _root_.PhaseTwo.HeightImage
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open CohomologyHeight

variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {U : Increasing K R} {V : Increasing K S} {f : R →ₐ[K] S}
    {P₁ : Submodule K R} {P₂ : Submodule K S}

/-- A filtered linear projection onto a prescribed subspace. -/
structure Extraction (U : Increasing K R) (P₁ : Submodule K R) where
  proj : R →ₗ[K] R
  filtered : ∀ m, ∀ x ∈ U.space m, proj x ∈ U.space m
  fixes : ∀ x ∈ P₁, proj x = x
  mem : ∀ x, proj x ∈ P₁

def Extraction.transfer (r : Extraction U P₁) (a : R ≃ₐ[K] S)
    (ha : U.Preserves V a.toAlgHom) (hb : V.Preserves U a.symm.toAlgHom)
    (hp : ∀ x, a x ∈ P₂ ↔ x ∈ P₁) : Extraction V P₂ where
  proj := a.toLinearMap.comp (r.proj.comp a.symm.toLinearMap)
  filtered m x hx := ha m _ (r.filtered m _ (hb m _ hx))
  fixes x hx := by
    change a (r.proj (a.symm x)) = x
    rw [r.fixes _ ((hp _).mp (by rwa [a.apply_symm_apply])),a.apply_symm_apply]
  mem x := (hp _).mpr (r.mem _)

theorem image_piece (p : U.Preserves V f) (r : Extraction U P₁) (s : Extraction V P₂)
    (hf : ∀ x, f (r.proj x) = s.proj (f x)) (m : ℤ) (z : V.Gr) :
    z ∈ (symbols U P₁ ⊓ U.grade m).map p.grMap.toLinearMap ↔
      z ∈ symbols V P₂ ⊓ V.grade m ∧ z ∈ p.grMap.range := by
  constructor
  · rintro ⟨x,⟨hx,hg⟩,rfl⟩
    have hp (y) (hy : y ∈ P₁) : f y ∈ P₂ := by
      rw [← r.fixes _ hy,hf]
      exact s.mem _
    exact ⟨⟨symbols_map p hp hx,p.grMap_grade hg⟩,x,rfl⟩
  rintro ⟨hz,hw⟩
  obtain ⟨y,hy,rfl⟩ := (symbols_grade m z).mp hz
  obtain ⟨z,hz⟩ := hw
  obtain ⟨a,rfl⟩ := U.proj_surjective z
  change p.grMap (U.proj a) = V.term m y at hz
  let x := U.toIndexedAlgebra.component m a
  have he : p.grMap (U.term m x) = V.term m y := by
    change p.grMap (U.component m (U.proj a)) = _
    rw [p.grMap_component,hz,V.component_term]
  rw [p.grMap_term,V.term_eq_iff] at he
  have he' := s.filtered (m-1) (f x.val - y.val) he
  rw [map_sub,s.fixes _ hy,← hf] at he'
  let v : U.space m := ⟨_,r.filtered m _ x.property⟩
  refine ⟨U.term m v,(symbols_grade m _).mpr ⟨v,r.mem _,rfl⟩,?_⟩
  change p.grMap (U.term m v) = V.term m y
  rw [p.grMap_term,V.term_eq_iff]
  exact he'

end
end PhaseTwo.HeightBigraded
