import PhaseTwo.OrbitFieldChainImage

/-! # Right invariance along dominant morphisms and scheme-theoretic images -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {H : AffineGroup K B} (f : G.Hom H)
local notation "tmap" => Algebra.TensorProduct.map


theorem image_ideal (U : G.SubgroupEquations) :
    (schemeImage (f.comp U.incl)).ideal = U.ideal.comap f.pull.toRingHom := by
  rw [schemeImage_ideal]
  ext b
  change Ideal.Quotient.mk U.ideal (f.pull b) = 0 ↔ f.pull b ∈ U.ideal
  exact Ideal.Quotient.eq_zero_iff_mem

theorem pull_fixed (I : Ideal A) (b : B) (hb : b ∈ right H (I.comap f.pull.toRingHom)) :
    f.pull b ∈ right G I := by
  intro S _ _ g j hj
  have ht : I.comap f.pull.toRingHom ≤ RingHom.ker (f.point j).eval.toRingHom :=
    fun _ ha => hj ha
  change (f.point (g*j)).eval b = (f.point g).eval b
  rw [map_mul]
  exact hb _ _ _ ht

theorem dominant_fixed (hf : Function.Injective f.pull) (I : Ideal A) (b : B) :
    f.pull b ∈ right G I ↔ b ∈ right H (I.comap f.pull.toRingHom) := by
  refine ⟨fun hb => ?_,pull_fixed f I b⟩
  let J := I.comap f.pull.toRingHom
  let q : (B ⧸ J) →ₐ[K] (A ⧸ I) := Ideal.quotientMapₐ I f.pull le_rfl
  have hq : Function.Injective q := Ideal.quotientMap_injective (I := I) (f := f.pull.toRingHom)
  let m := tmap f.pull q
  have hl : Point.extend m (left H J) = f.point (left G I) := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change tmap f.pull q (b ⊗ₜ[K] 1) = (f.pull b) ⊗ₜ[K] (1 : A ⧸ I)
    rw [map_tmul,map_one]
  have hr : Point.extend m (test H J) = f.point (test G I) := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change tmap f.pull q ((1:B) ⊗ₜ[K] Ideal.Quotient.mk J b) =
      (1:A) ⊗ₜ[K] Ideal.Quotient.mk I (f.pull b)
    rw [map_tmul,map_one]
    rfl
  apply (right_test H J b).mpr
  apply tensor_injective hf hq
  change (Point.extend m (left H J * test H J)).eval b = (Point.extend m (left H J)).eval b
  rw [map_mul,hl,hr,← map_mul]
  exact (right_test G I (f.pull b)).mp hb

theorem dominant_scheme (hf : Function.Injective f.pull) (U : G.SubgroupEquations) (b : B) :
    U.incl.RightFixed (f.pull b) ↔ (schemeImage (f.comp U.incl)).incl.RightFixed b := by
  rw [← right_iff,← right_iff,image_ideal,dominant_fixed f hf]

theorem dominant_map (hf : Function.Injective f.pull) (I : Ideal A) :
    (right H (I.comap f.pull.toRingHom)).map f.pull = right G I ⊓ f.pull.range := by
  apply le_antisymm
  · rintro _ ⟨b,hb,rfl⟩
    exact ⟨pull_fixed f I b hb,⟨b,rfl⟩⟩
  rintro _ ⟨hb,b,rfl⟩
  exact ⟨b,(dominant_fixed f hf I b).mp hb,rfl⟩

end
end PhaseTwo.OrbitFieldChain
