import SpinIdentityComponent
import PhaseTwo.SplitOpenImage
import PhaseTwo.ManuscriptLateSpRecognition
import PhaseTwo.ResidualFinite
import PhaseTwo.RepDChange

/-!
# A finite fppf cover of the scheme image

A dominant homomorphism of integral algebraic groups over the algebraically
closed base is onto on field points. Apply the release's orbit flatness and
use the actual kernel over the double overlap to descend squares. This last
step requires control over nonreduced algebras.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}

def atOne (K : Type) [Field K] [Algebra K R] (u : R) :=
  Ideal.Quotient.mkₐ K (Ideal.span ({u-1} : Set R))

theorem reduce_unit (K : Type) [Field K] [Algebra K R] (u : R) : atOne K u u = 1 := by
  rw [← sub_eq_zero,← map_one (atOne K u),← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- If a kernel point is labelled by u in μ₂, it becomes the identity
modulo u - 1. This condition alone is only used to descend squares. -/
structure KernelControl (π : G.Hom H) : Prop where
  central : ∀ {S : Type} [CommRing S] [Algebra K S] (z : G.Point S),
    π.point z = 1 → z ∈ Subgroup.center (G.Point S)
  thin : ∀ {S : Type} [CommRing S] [Algebra K S] (z : G.Point S),
    π.point z = 1 → ∃ u : S, u^2 = 1 ∧ Point.extend (atOne K u) z = 1

variable {π : G.Hom H} {f : G.Hom L} {i : L.Hom H}

theorem KernelControl.factor (h : KernelControl π) (e : i.comp f = π) : KernelControl f := by
  have he {S : Type} [CommRing S] [Algebra K S] {z : G.Point S} (hz : f.point z = 1) :
      π.point z = 1 := by
    rw [← e]
    exact (congrArg i.point hz).trans (map_one _)
  exact ⟨fun z hz => h.central z (he hz),fun z hz => h.thin z (he hz)⟩

section
variable [CharP K 2]

theorem reduce_square {u x y : R} (hu : u^2 = 1) (he : atOne K u x = atOne K u y) :
    x^2 = y^2 := by
  rcases subsingleton_or_nontrivial R with h|h
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  have hx : x-y ∈ Ideal.span ({u-1} : Set R) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change atOne K u (x-y) = 0
    rw [map_sub,he,sub_self]
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hx
  have hs (r s : R) : (r-s)^2 = r^2 - s^2 := by
    rw [sub_eq_add_neg,CharTwo.add_sq,neg_sq,sub_eq_add_neg,CharTwo.neg_eq]
  apply sub_eq_zero.mp
  rw [← hs,ha,mul_pow,hs,hu,one_pow,sub_self,zero_mul]

theorem KernelControl.fiber_square (h : KernelControl π) (x y : G.Point R)
    (he : π.point x = π.point y) (a : A) : x.eval a ^ 2 = y.eval a ^ 2 := by
  obtain ⟨u,hu,he'⟩ := h.thin (x*y⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
  rw [map_mul,map_inv,mul_inv_eq_one] at he'
  exact reduce_square (K := K) hu (congrArg (fun z => Point.eval z a) he')

theorem KernelControl.squares (h : KernelControl π) (hf : FaithfullyFlat π.pull.toRingHom) :
    Local.Squares π.pull.toRingHom := by
  let := π.pull.toAlgebra
  let : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq fun k => (π.pull.commutes k).symm
  let S := A ⊗[B] A
  let u : A →ₐ[K] S := (includeLeft (R := B) (S := B) (A := A) (B := A)).restrictScalars K
  let v : A →ₐ[K] S := (includeRight (R := B) (A := A) (B := A)).restrictScalars K
  have he : π.point (⟨u⟩ : G.Point S) = π.point ⟨v⟩ := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    exact ((includeLeft (R := B) (S := B) (A := A) (B := A)).commutes b).trans
      ((includeRight (R := B) (A := A) (B := A)).commutes b).symm
  intro a
  have hs : u a ^ 2 = v a ^ 2 := h.fiber_square _ _ he a
  rw [←map_pow,←map_pow] at hs
  exact Pure.equalizer (show Faithful B A from hf).pure _ hs
end

section
variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [IsDomain A] [IsDomain B]

theorem dominant_onto (hi : Function.Injective π.pull) :
    Function.Surjective (π.point (R := K)) := by
  obtain ⟨s,hs,hop⟩ := SplitOpen.domain_image π.pull hi
  have ho (y : H.Point K) (hy : y.eval s ≠ 0) : ∃ x : G.Point K, π.point x = y := by
    obtain ⟨p,hp⟩ := hop y.eval hy
    exact ⟨⟨p⟩,Point.ext hp⟩
  intro y
  have ht : H.rightPull y s ≠ 0 := by
    intro hz
    have he := congrArg (H.rightPull y⁻¹) hz
    rw [← AlgHom.comp_apply,← H.rightPull_mul,inv_mul_cancel,H.rightPull_one,
      AlgHom.id_apply,map_zero] at he
    exact hs he
  obtain ⟨z,hz⟩ : ∃ z : H.Point K, z.eval (s * H.rightPull y s) ≠ 0 := by
    by_contra! he
    exact (mul_ne_zero hs ht) (H.separating_of_reduced fun z => (he z).trans (map_zero _).symm)
  rw [map_mul,translated] at hz
  obtain ⟨a,ha⟩ := ho z (left_ne_zero_of_mul hz)
  obtain ⟨b,hb⟩ := ho (z*y) (right_ne_zero_of_mul hz)
  exact ⟨a⁻¹*b,by rw [map_mul,map_inv,ha,hb,inv_mul_cancel_left]⟩

theorem dominant_isogeny [CharP K 2] (hi : Function.Injective π.pull) (h : KernelControl π) :
    CentralIsogeny π := by
  have hf := Sp.surjective_flat H.separating_of_reduced (dominant_onto hi)
  exact ⟨Residual.square_finite hi (h.squares hf),hf,fun _ _ _ => h.central⟩

end

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

abbrev image (π : G.Hom H) := (π.point (R := K)).range

def toImage (π : G.Hom H) : G.Hom (Hull.scheme (image π)) where
  pull := Ideal.Quotient.liftₐ _ π.pull (by
    intro b hb
    apply G.separating_of_reduced
    intro x
    exact (hb _ ⟨x,rfl⟩).trans (map_zero _).symm)
  product := by
    intro S _ _ x y
    apply Hull.point_inj (image π)
    rw [map_mul]
    exact map_mul π.point x y

theorem image_comp (π : G.Hom H) : (Hull.incl (image π)).comp (toImage π) = π :=
  Hom.generic_ext rfl

theorem image_injective (π : G.Hom H) : Function.Injective (toImage π).pull := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := Hull.onto (image π) x
  apply (Hull.zero_iff _ _).mpr
  rintro _ ⟨g,rfl⟩
  rw [Hom.point_eval,show π.pull a = 0 from hx,map_zero]

theorem image_isogeny [Algebra.FiniteType K B] [CharP K 2] (h : KernelControl π) :
    CentralIsogeny (toImage π) := by
  let := Algebra.FiniteType.of_surjective _ (Hull.onto (image π))
  let := Function.Injective.isDomain _ (image_injective π)
  exact dominant_isogeny (image_injective π) (h.factor (image_comp π))

end
end PhaseTwo.ManuscriptLate.SpinComparison
