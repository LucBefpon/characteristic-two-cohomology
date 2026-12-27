import PhaseTwo.ManuscriptLateCentral
import PhaseTwo.ResidualFactorCoordinates
import PhaseTwo.RepDTorus

/-! # Corollary on translations, the fibers over individual involutions

Every ground-field involution lifts through a central isogeny. On
arbitrary test algebras, any two involutions above the same point
differ by a unique central kernel element killed by two.
-/
namespace PhaseTwo.ManuscriptLate.LocusDescent
noncomputable section
open CharTwo CharTwo.AffineGroup
open PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

theorem finite (hπ : CentralIsogeny π) : π.pullI.toRingHom.Finite := by
  let := π.pull.toRingHom.toAlgebra
  let : Module.Finite B A := hπ.finite
  let := π.pullI.toRingHom.toAlgebra
  let v : A →ₛₗ[(Inversion.restrict G.σ).toRingHom] L.Involutions :=
    { (Inversion.restrict L.σ).toAddMonoidHom with
      map_smul' := fun b a => by
        change Inversion.restrict L.σ (π.pull b * a) =
          π.pullI (Inversion.restrict G.σ b) * Inversion.restrict L.σ a
        rw [Hom.pullI_restrict,map_mul] }
  exact Module.Finite.of_surjective v (Inversion.restrict_surjective L.σ)

theorem central_kernel (hπ : CentralIsogeny π) {z : L.Point R} (h : π.point z = 1) :
    z ∈ SchemeCenter.points L R := by
  intro U _ _ f
  apply hπ.central
  change Point.extend f (π.point z) = 1
  rw [h,map_one]

theorem difference (hπ : CentralIsogeny π) {x y : L.Point R}
    (hx : x^2 = 1) (hy : y^2 = 1) (he : π.point x = π.point y) :
    π.point (x*y⁻¹) = 1 ∧ (x*y⁻¹)^2 = 1 := by
  have h : π.point (x*y⁻¹) = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
  have hc : Commute (x*y⁻¹) y :=
    (Subgroup.mem_center_iff.mp (hπ.central R _ h) y).symm
  have hv := hc.mul_pow 2
  rw [inv_mul_cancel_right,hx,hy,mul_one] at hv
  exact ⟨h,hv.symm⟩

theorem unique_translation (hπ : CentralIsogeny π) {x y : L.Point R}
    (hx : OnLocus x) (hy : OnLocus y) (he : π.point x = π.point y) :
    ∃! z : L.Point R, π.point z = 1 ∧ z^2 = 1 ∧ z*y = x := by
  obtain ⟨h,h'⟩ := difference hπ hx.square hy.square he
  exact ⟨_,⟨h,h',inv_mul_cancel_right x y⟩,fun _ hz => eq_mul_inv_of_mul_eq hz.2.2⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem lift (red : L.Reductive) (hπ : CentralIsogeny π) {y : G.Point K} (hy : y^2 = 1) :
    ∃ x : L.Point K, x^2 = 1 ∧ π.point x = y := by
  obtain ⟨x,hx⟩ := hπ.point_surjective y
  obtain ⟨F⟩ := flag_existence K L red
  let C := (π.point (R := K)).ker
  let : Finite C := hπ.ker_finite
  have ht (c : C) : c.val ∈ F.T.τ.range :=
    Rep.fixed_maximal red F.maximal fun t =>
      (Subgroup.mem_center_iff.mp (hπ.central K _ c.property) _).symm
  have hi : Function.Injective (fun c : C => c^2) := by
    intro a b hab
    obtain ⟨u,hu⟩ := ht a
    obtain ⟨v,hv⟩ := ht b
    have h : F.T.τ (u^2) = F.T.τ (v^2) := by
      rw [map_pow,map_pow,hu,hv]
      exact congrArg Subtype.val hab
    apply Subtype.ext
    rw [← hu,← hv,Residual.units_square_injective (F.T.injective h)]
  have hx₂ : x^2 ∈ C := MonoidHom.mem_ker.mpr (by rw [map_pow,hx,hy])
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hi ⟨_,hx₂⟩
  have hh : z.val^2 = x^2 := congrArg Subtype.val hz
  have hc : Commute x z.val := Subgroup.mem_center_iff.mp (hπ.central K _ z.property) x
  refine ⟨x*z.val⁻¹,?_,?_⟩
  · rw [hc.inv_right.mul_pow,inv_pow,hh,mul_inv_cancel]
  rw [map_mul,map_inv,show π.point z.val = 1 from z.property,inv_one,mul_one,hx]

variable [Algebra.FiniteType K B]

theorem injective (red : L.Reductive) (hπ : CentralIsogeny π) :
    Function.Injective π.pullI := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  obtain ⟨b,rfl⟩ := Inversion.restrict_surjective G.σ a
  rw [Hom.pullI_restrict]
  intro h
  apply onLocus_ext
  intro y hy
  obtain ⟨x,hx,rfl⟩ := lift red hπ hy
  have hu := congrArg (involutionEval x hx) h
  rw [involutionEval_restrict,map_zero] at hu
  exact hu

end
end PhaseTwo.ManuscriptLate.LocusDescent
