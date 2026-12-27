import PhaseTwo.RepDMaps
import PhaseTwo.DerivedCoverDiagonalization

/-!
# Covering the involution locus on geometric points

Squaring is bijective on the finite group of geometric kernel points.
This argument concerns points only. Descent of regular functions uses
an independent calculation over nonreduced algebras.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {D : AffineGroup K C}
    {F : G.Flag} {d : F.Data} {π : Y.Hom G}

variable [CharP K 2] [IsAlgClosed K]

omit [CharP K 2] in
theorem detected [Algebra.FiniteType K A] {a b : G.Involutions}
    (h : ∀ (g : G.Point K) (hg : g^2 = 1), involutionEval g hg a = involutionEval g hg b) :
    a = b := by
  let := Inversion.locus_reduced G.σ
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply (Vertex.vanishes_iff_radical K ⊥ (a-b)).mp
  intro f _
  obtain ⟨⟨g,hg⟩,rfl⟩ := (G.involutionPoints (R := K)).symm.surjective f
  rw [map_sub]
  exact sub_eq_zero.mpr (h g hg)

variable [Algebra.FiniteType K B]

theorem lift_point (red : Y.Reductive) (hπ : CentralIsogeny π)
    (x : G.Point K) (hx : x^2 = 1) : ∃ y : Y.Point K, y^2 = 1 ∧ π.point y = x := by
  let H := (π.point (R := K)).ker
  let : Finite H := hπ.ker_finite
  have hc (z : H) := hπ.central K z.val z.property
  have hs : Function.Injective (fun z : H => z^2) := by
    intro u v h
    apply Subtype.ext
    apply mul_inv_eq_one.mp
    apply center_involution_eq_one red
      ((Subgroup.center _).mul_mem (hc u) ((Subgroup.center _).inv_mem (hc v)))
    have hh : Commute u.val v.val⁻¹ := (Subgroup.mem_center_iff.mp (hc u) _).symm
    rw [hh.mul_pow,inv_pow,show u.val^2 = v.val^2 from congrArg Subtype.val h,mul_inv_cancel]
  obtain ⟨y,rfl⟩ := hπ.point_surjective x
  obtain ⟨c,hc'⟩ := Finite.surjective_of_injective hs
    (⟨y^2,by rw [MonoidHom.mem_ker,map_pow,hx]⟩ : H)
  refine ⟨y * c.val⁻¹,?_,by rw [map_mul,map_inv,show π.point c.val = 1 from c.property,inv_one,mul_one]⟩
  have hh : Commute y c.val⁻¹ :=
    Subgroup.mem_center_iff.mp ((Subgroup.center _).inv_mem (hc c)) y
  rw [hh.mul_pow,inv_pow,show c.val^2 = y^2 from congrArg Subtype.val hc',mul_inv_cancel]

theorem pull_injective [Algebra.FiniteType K A] (red : Y.Reductive) (hπ : CentralIsogeny π) :
    Function.Injective π.pullI := by
  intro a b hab
  apply detected
  intro x hx
  obtain ⟨y,hy,rfl⟩ := lift_point red hπ x hx
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ a
  obtain ⟨b,rfl⟩ := Inversion.restrict_surjective G.σ b
  exact congrArg (involutionEval y hy) hab

end
end PhaseTwo.ManuscriptNormal
