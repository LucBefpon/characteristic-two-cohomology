import CharTwo.ArcResults
import CharTwo.SymbolActionGrading

/-!
# Rationality of the untwisted punctured section algebra

A priori the algebra of sections is a compatible family in localizations.
We obtain a rational action by embedding its inverse twist in the left
regular representation, using the squares on the open orbit.
-/
namespace CharTwo
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

namespace AffineGroup
variable {G : AffineGroup K A}

/-- A linear retraction from the coordinate algebra turns translation
of a fixed regular function into a regular vector-valued function. -/
theorem regularL_retract (r : A →ₗ[K] B) (x : A) :
    ∃ t : B ⊗[K] A, ∀ g : G.Point K, specialize B g t = r (G.regularL g x) := by
  change ∃ t : B ⊗[K] A, ∀ g : G.Point K, specialize B g t =
    r (((base A g)⁻¹ * G.generic).eval x)
  simp only [Point.mul_eval]
  generalize G.Δ x = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s+t,fun g => by rw [map_add,hs,ht,map_add,map_add]⟩
  | tmul a b =>
    refine ⟨r b ⊗ₜ[K] G.σ a,fun g => ?_⟩
    rw [specialize_simple,productMap_apply_tmul,Point.inv_eval,← map_smul,Algebra.smul_def]
    rfl

theorem AlgebraAction.regular_of_embedding (π : G.Point K →* (B →ₐ[K] B))
    (f : B →ₐ[K] A) (inj : Function.Injective f)
    (eq : ∀ g x, f (π g x) = G.regularL g (f x)) :
    AlgebraAction.Regular π := by
  obtain ⟨r,hr⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  intro x
  obtain ⟨t,ht⟩ := regularL_retract (G := G) r (f x)
  exact ⟨t,fun g => by rw [ht,← eq]; exact LinearMap.congr_fun hr _⟩

end AffineGroup

namespace Untwist
variable [CharP K 2] [CharP A 2] [IsReduced A] [IsAlgClosed K]
  (f : B →ₐ[K] A) (hs : ∀ x, f x ∈ squares K A)

def liftSquares (f : B →ₐ[K] A) (hs : ∀ x, f x ∈ squares K A) :
    Untwist K B →ₐ[K] A :=
  let e := AlgEquiv.ofInjective (squash K A) squash_injective
  e.symm.toAlgHom.comp ((extend f).codRestrict _ (fun x => by
    obtain ⟨a,ha⟩ := (mem_squares_iff (K := K) _).mp (hs (val x))
    exact ⟨a,congrArg (of K A) ha⟩))

theorem liftSquares_sq (x : Untwist K B) : liftSquares f hs x ^ 2 = f (val x) := by
  let e := AlgEquiv.ofInjective (squash K A) squash_injective
  have hm : extend f x ∈ (squash K A).range := by
    obtain ⟨a,ha⟩ := (mem_squares_iff (K := K) _).mp (hs (val x))
    exact ⟨a,congrArg (of K A) ha⟩
  exact (of K A).injective (congrArg Subtype.val (e.apply_symm_apply ⟨_,hm⟩))

theorem liftSquares_injective (inj : Function.Injective f) : Function.Injective (liftSquares f hs) := by
  intro x y h
  apply (of K B).symm.injective
  apply inj
  change f (val x) = f (val y)
  rw [← liftSquares_sq f hs,← liftSquares_sq f hs,h]

end Untwist

namespace AffineGroup.Arc
open Vertex
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [IsReduced A]
  {G : AffineGroup K A} (c : G.Arc K) (ht : c.tangent ≠ 0) (s : G.Smooth)

include s in
theorem section_squares_of_smooth (x : Puncture G.polyD) :
    c.evSections ht x ∈ squares K A :=
  c.section_squares s (fun _ _ he => G.separating_of_smooth s (congrFun he)) ht x

def sectionRoot : Untwist K ↥(Puncture G.polyD) →ₐ[K] A :=
  let := G.coordinate_char
  Untwist.liftSquares (c.evSections ht) (c.section_squares_of_smooth ht s)

theorem sectionRoot_sq (x : Untwist K ↥(Puncture G.polyD)) :
    c.sectionRoot ht s x ^ 2 = c.evSections ht (Untwist.val x) :=
  let := G.coordinate_char
  Untwist.liftSquares_sq (c.evSections ht) (c.section_squares_of_smooth ht s) x

def sectionPoints : G.Point K →* (Untwist K ↥(Puncture G.polyD) →ₐ[K] Untwist K ↥(Puncture G.polyD)) where
  toFun g := Untwist.map (actSections g)
  map_one' := by rw [actSections_one]; rfl
  map_mul' g h := by rw [actSections_mul]; rfl

theorem sectionRoot_left (g : G.Point K) (x : Untwist K ↥(Puncture G.polyD)) :
    c.sectionRoot ht s (sectionPoints (G := G) g x) = G.regularL g (c.sectionRoot ht s x) := by
  let := G.coordinate_char
  apply frobenius_inj A 2
  change _ ^ 2 = leftPull g _ ^ 2
  rw [← map_pow (leftPull g),c.sectionRoot_sq,c.sectionRoot_sq]
  exact c.evSections_act ht g (Untwist.val x)

variable [IsReduced ↥(Puncture G.polyD)] (dom : Function.Injective c.orbit.coneVelocity)

include dom in
theorem sectionRoot_injective : Function.Injective (c.sectionRoot ht s) :=
  let := G.coordinate_char
  Untwist.liftSquares_injective (c.evSections ht) (c.section_squares_of_smooth ht s) (c.evSections_injective ht dom)

include ht s dom in
theorem section_rational :
    ∃ X : G.AlgebraAction (Untwist K ↥(Puncture G.polyD)),
      ∀ g, X.act g = sectionPoints (G := G) g :=
  AlgebraAction.of_regular (G.separating_of_smooth s) (sectionPoints (G := G))
    (AlgebraAction.regular_of_embedding _ _ (c.sectionRoot_injective ht s dom) (c.sectionRoot_left ht s))

end AffineGroup.Arc
end
end CharTwo
