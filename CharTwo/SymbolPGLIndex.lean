import CharTwo.SymbolPGLRootMap
import CharTwo.VertexSchemeTorusPoints

/-!
# The lattice map for the central quotient

As a map on the actual Laurent coordinate rings, the restriction
sends the primitive positive character of PGL₂ to the square of
the primitive positive character of SL₂. It selects precisely the
even indices, preserving both height and internal degree.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice
attribute [local instance] finite_type

variable {K : Type} [Field K] [CharP K 2] {F : (S K).Flag} {J : (group K).Flag}

def Matched.torusMap (h : Matched K F J) :
    (Hull.scheme F.T.τ.range).Hom (Hull.scheme J.T.τ.range) where
  pull := Ideal.Quotient.liftₐ (Hull.ideal J.T.τ.range)
    ((Hull.π F.T.τ.range).comp (projection K).pull) fun a ha =>
      (Hull.zero_iff F.T.τ.range _).mpr (fun g hg => ha ((projection K).point g)
        (by rw [h.torus];exact ⟨g,hg,rfl⟩))
  product := by
    intro R _ _ x y
    apply Hull.point_inj J.T.τ.range
    rw [map_mul]
    change (projection K).point ((Hull.incl F.T.τ.range).point (x*y)) =
      (projection K).point ((Hull.incl F.T.τ.range).point x) *
        (projection K).point ((Hull.incl F.T.τ.range).point y)
    rw [map_mul,map_mul]

theorem Matched.torusMap_point (h : Matched K F J) {R : Type} [CommRing R] [Algebra K R]
    (x : (Hull.scheme F.T.τ.range).Point R) :
    (Hull.incl J.T.τ.range).point (h.torusMap.point x) =
      (projection K).point ((Hull.incl F.T.τ.range).point x) := rfl

variable [IsAlgClosed K] (b : F.Data) (d : J.Data)

def weightMap : J.P →ₗ[ℤ] F.P where
  toFun x := d.degree x • SL2.ω b
  map_add' x y := by rw [d.degree_add,add_smul]
  map_smul' n x := by
    change Lattice.pair (n • x) d.η • SL2.ω b = n • d.degree x • SL2.ω b
    rw [Lattice.smul_pair,mul_smul]
    rfl

theorem weightMap_root : weightMap b d (α d) = SL2.ω b + SL2.ω b := by
  change d.degree (α d) • SL2.ω b = _
  rw [degree_α,two_zsmul]

theorem weightMap_index (q : ℕ) : weightMap b d (index d q).val =
    (SL2.index b (2*q)).val := by
  change d.degree (index d q).val • SL2.ω b = (2*q) • SL2.ω b
  rw [index_degree,← Nat.cast_ofNat (R := ℤ) (n := 2),← Nat.cast_mul,Nat.cast_smul_eq_nsmul]

theorem weightMap_degree (x : J.P) : b.degree (weightMap b d x) = d.degree x := by
  change Lattice.pair (d.degree x • SL2.ω b) b.η = _
  rw [Lattice.smul_pair,show Lattice.pair (SL2.ω b) b.η = 1 from SL2.degree_ω b,mul_one]

theorem weightMap_height (x : J.P) : b.height (weightMap b d x) = d.height x := by
  rw [SL2.height,height,weightMap_degree]

theorem weightMap_injective : Function.Injective (weightMap b d) := by
  intro x y he
  apply degree_injective d
  rw [←weightMap_degree b d x,←weightMap_degree b d y,he]

theorem weightMap_range (y : F.P) :
    y ∈ LinearMap.range (weightMap b d) ↔ ∃ z : F.P, y = z+z := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨n,rfl⟩ := primitive d x
    rw [map_smul,weightMap_root,smul_add]
    exact ⟨_,rfl⟩
  rintro ⟨z,rfl⟩
  exact ⟨b.degree z • α d,by rw [map_smul,weightMap_root,smul_add,SL2.coordinates_weight]⟩

namespace Matched
variable (h : Matched K F J)
include h

theorem character_pull (x : J.P) (t u) (hu : J.T.τ u = (projection K).point (F.T.τ t)) :
    character x u = character (weightMap b d x) t := by
  obtain ⟨n,rfl⟩ := primitive d x
  rw [map_smul,weightMap_root,character_smul,character_smul,h.root b d _ _ hu]

theorem coordinate_pull (x : J.P) :
    h.torusMap.pull (J.T.characterCoord x) = F.T.characterCoord (weightMap b d x) := by
  apply F.T.coord_ext
  intro t
  obtain ⟨u,hu⟩ := h.image_parameter t
  have he : h.torusMap.point (F.T.chartPoint t) = J.T.chartPoint u :=
    Hull.point_inj J.T.τ.range hu.symm
  rw [←Hom.point_eval,he,J.T.chartPoint_eval,F.T.chartPoint_eval,h.character_pull b d _ _ _ hu]

theorem index_pull (q : ℕ) :
    h.torusMap.pull (J.T.characterCoord (index d q).val) =
      F.T.characterCoord (SL2.index b (2*q)).val := by
  rw [h.coordinate_pull b d,weightMap_index]

theorem primitive_pull :
    h.torusMap.pull (J.T.characterCoord (α d)) = (F.T.characterCoord (SL2.ω b))^2 := by
  rw [h.coordinate_pull b d,weightMap_root,F.T.characterCoord_add,pow_two]

theorem primitive_test {R : Type} [CommRing R] [Algebra K R]
    (x : (Hull.scheme F.T.τ.range).Point R) :
    (h.torusMap.point x).eval (J.T.characterCoord (α d)) =
      (x.eval (F.T.characterCoord (SL2.ω b)))^2 := by
  rw [Hom.point_eval,h.primitive_pull b d,map_pow]

end Matched
end
end CharTwo.PGL2
