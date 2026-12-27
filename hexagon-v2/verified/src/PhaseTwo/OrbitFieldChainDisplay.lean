import PhaseTwo.OrbitFieldChainRoots
import CharTwo.BarFunctorInvariants

/-! # Unconditional orbit-image intersections and restriction on the actual closure -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit


/-- Everything in the display is a subalgebra of K[G]. The right
conditions use arbitrary algebras. The reduction is used as a closed
subscheme, so that the statement also applies over imperfect fields. -/
structure Display (X : G.AlgebraAction B) (p : B →ₐ[K] K) : Prop where
  smooth : G.Smooth
  injective : Function.Injective (pull X p)
  coordinates : relative (image X p) ≤ invariant X p
  intersection : invariant X p = image X p ⊓ squares K A
  scheme : invariant X p = fullRight X p ⊓ squares K A
  reduced : invariant X p = redRight X p ⊓ squares K A
  restriction : invariant X p ≤ image X p
  right : image X p ≤ fullRight X p
  right_red : fullRight X p ≤ redRight X p
  lower : relative (redRight X p) ≤ invariant X p
  onto : X.lieInvariants.map (res X p) = (OrbitField.action X p).lieInvariants

variable {L : Type} [Field L] [Algebra K L]
open Scalar
variable [IsAlgClosed L] [Algebra.FiniteType K A] [CharP K 2] [CharP L 2]
    {C : Type} [CommRing C] [Algebra L C] {j : B →+* C} (w : Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hw : FieldTest.Compatible w X Y)
    {p : B →ₐ[K] K} {q : C →ₐ[L] L} (hp : ∀ b, q (j b) = algebraMap K L (p b))
include hw hp

theorem lift_from_ambient (s : G.Smooth) (h : Full Y q)
    {a : A} (ha : a ∈ invariant X p) : ∃ b ∈ X.lieInvariants, X.orbitAt p b = a := by
  have hr := (geometric_square w hw hp s h a).mp ha
  rw [Y.reducedRight_eq q ((G.extendField L).separating_of_smooth (s.extendField L))] at hr
  obtain ⟨z,hz,hb⟩ := hr
  obtain ⟨c,hc,e⟩ := h z hz
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  rw [← first_eq_lie]
  let v := Scalar.Extends.original K L A
  refine ⟨w.part u c,BarFunctor.part_first w X Y hw u hc,?_⟩
  have he : Y.orbitAt q c = (includeRight : A →ₐ[K] L ⊗[K] A).toRingHom a := e.trans hb
  rw [← w.part_natural v (X.orbitAt p) (Y.orbitAt q) (KernelField.orbit_apply w hw hp),
    he,v.part_apply,hu,one_smul]

theorem display (s : G.Smooth) (h : Full Y q) : Display X p := by
  have hi := invariant_le X p
  have hf := image_le X p
  have hm := full_le X p
  have hs := invariant_square X p s
  have hr := right_lower w hw hp s h
  refine ⟨s,pull_injective X p,coordinate_squares X p,intersection X p s,
    le_antisymm (le_inf (hi.trans hf) hs) ((inf_le_inf hm le_rfl).trans hr),
    le_antisymm (le_inf (hi.trans (hf.trans hm)) hs) hr,hi,hf,hm,
    (relative_inf _).trans hr,?_⟩
  apply le_antisymm
  · rintro _ ⟨b,hb,rfl⟩
    rw [← first_eq_lie] at hb ⊢
    exact Equivariant.on_first (OrbitField.equivariant X p) hb
  intro b hb
  have ha : pull X p b ∈ invariant X p := ⟨⟨b,hb⟩,rfl⟩
  obtain ⟨c,hc,he⟩ := lift_from_ambient w hw hp s h ha
  exact ⟨c,hc,pull_injective X p ((pull_res X p c).trans he)⟩

end
end PhaseTwo.OrbitFieldChain
