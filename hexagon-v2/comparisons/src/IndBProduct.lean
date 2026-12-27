import IndBComparison

/-!
Section multiplication from multiplication of the two fibre coordinates.
No compatibility of the Borel characters with addition is assumed.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A R S T : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  {G : AffineGroup K A} {F : G.Flag}
  (d : F.Data) (red : G.Reductive) (a b : F.P)

theorem lower_add (v : (Hull.scheme F.minus).Point R) :
    (d.lowerCharacter red (a+b)).hom R v =
      (d.lowerCharacter red a).hom R v * (d.lowerCharacter red b).hom R v := by
  change (d.borelCharacter_groupLike red (a+b)).character R v =
    (d.borelCharacter_groupLike red a).character R v *
      (d.borelCharacter_groupLike red b).character R v
  simp only [d.borelCharacter_laurent,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem lower_zero (v : (Hull.scheme F.minus).Point R) :
    (d.lowerCharacter red 0).hom R v = 1 := by
  change (d.borelCharacter_groupLike red 0).character R v = 1
  simp only [d.borelCharacter_laurent,Pi.zero_apply,zpow_zero,Finset.prod_const_one]

/-- Changing the common frame has the same effect on the product as
changing frames in the two factors separately. -/
theorem frame_product (g : G.Point R) (v : (Hull.scheme F.minus).Point R) (x y : R) :
    frame (closed F) (d.lowerCharacter red (a+b)) (g * ((Hull.incl F.minus).point v)⁻¹)
        (((d.lowerCharacter red a).hom R v : R) * x *
          (((d.lowerCharacter red b).hom R v : R) * y)) =
      frame (closed F) (d.lowerCharacter red (a+b)) g (x*y) := by
  rw [mul_mul_mul_comm,←Units.val_mul,←lower_add,change_frame]

def product (x : Sections d red a R) (y : Sections d red b R) : Sections d red (a+b) R :=
  H0.build (closed F) (d.lowerCharacter red (a+b))
    (fun f g => x.value f g * y.value f g)
    (by
      intro S _ _ f g v
      rw [H0.change,H0.change,lower_add,Units.val_mul,mul_mul_mul_comm])
    (by
      intro S T _ _ _ _ f u g
      rw [map_mul,H0.natural,H0.natural])

def unit (R : Type) [CommRing R] [Algebra K R] : Sections d red 0 R :=
  H0.build (closed F) (d.lowerCharacter red 0) (fun _ _ => 1)
    (by
      intro S _ _ f g v
      rw [lower_zero,Units.val_one,mul_one])
    (fun _ u _ => map_one u)

theorem product_value (x : Sections d red a R) (y : Sections d red b R)
    (f : R →ₐ[K] S) (g : G.Point S) :
    (product d red a b x y).value f g = x.value f g * y.value f g := by
  unfold product
  exact H0.build_value _ _ _ _ _ _ _

theorem unit_value (f : R →ₐ[K] S) (g : G.Point S) :
    (unit d red R).value f g = 1 := by
  unfold unit
  exact H0.build_value _ _ _ _ _ _ _

theorem product_natural (x : Sections d red a R) (y : Sections d red b R) (i : R →ₐ[K] S) :
    (product d red a b x y).restrict i = product d red a b (x.restrict i) (y.restrict i) := by
  apply H0.ext
  intro T _ _ f g
  rw [H0.restrict_value,product_value,product_value,H0.restrict_value,H0.restrict_value]

theorem product_action (u : G.Point R) (x : Sections d red a R) (y : Sections d red b R) :
    act d red (a+b) R u (product d red a b x y) =
      product d red a b (act d red a R u x) (act d red b R u y) := by
  change H0.translate u _ = product d red a b (H0.translate u x) (H0.translate u y)
  apply H0.ext
  intro S _ _ f g
  rw [H0.translate_value,product_value,product_value,H0.translate_value,H0.translate_value]

/-- The section product agrees with the actual rational Cartan pair. -/
theorem ground_product (x : d.nabla a) (y : d.nabla b) :
    ground d red (a+b) ((d.cartanPair red a b).val (x ⊗ₜ[K] y)) =
      product d red a b (ground d red a x) (ground d red b y) := by
  apply H0.ext
  intro S _ _ f g
  rw [product_value,ground_value,ground_value,ground_value,d.cartanPair_test]

theorem ground_unit :
    ground d red 0 ⟨1,d.nabla_one⟩ = unit d red K := by
  have he : d.sectionCoordinate red 0 ⟨1,d.nabla_one⟩ = 1 := by
    apply G.separating_of_smooth red.smooth
    intro g
    rw [d.coordinate_value,map_one]
    rfl
  apply H0.ext
  intro S _ _ f g
  rw [ground_value,he,map_one,unit_value]

/-- The product test over all R with independent scalar coefficients. -/
theorem over_product_tmul (r s : R) (x : d.nabla a) (y : d.nabla b) :
    over d red (a+b) R ((r*s) ⊗ₜ[K] ((d.cartanPair red a b).val (x ⊗ₜ[K] y))) =
      product d red a b (over d red a R (r ⊗ₜ[K] x)) (over d red b R (s ⊗ₜ[K] y)) := by
  apply H0.ext
  intro S _ _ f g
  rw [product_value,over_tmul,over_tmul,over_tmul,d.cartanPair_test,map_mul,mul_mul_mul_comm]

#print axioms frame_product
#print axioms product_action
#print axioms ground_product
#print axioms over_product_tmul

end IndB.Borel
