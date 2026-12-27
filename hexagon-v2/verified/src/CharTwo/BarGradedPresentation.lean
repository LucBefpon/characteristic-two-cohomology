import CharTwo.BarGradedLabels
import CharTwo.BarGradedHeightZero
import CharTwo.BarGradedUpper
import CharTwo.DerivedNaturality

/-!
# Statements using only the external height and section sums

The input filtration is on the original algebra. The rational actions
are obtained on all of its successive quotients, and the grading condition
is vanishing of every coefficient outside the given height or degree.
-/

noncomputable section

open scoped TensorProduct
open AddMonoidAlgebra

namespace CharTwo.AffineGroup.Flag.Data

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag}
    (d : F.Data) (X : G.AlgebraAction B)

def UpperPresentation : Prop :=
  ∃ e : d.SchemeUpperIso X,
    RationalIso e.upperAction e.monomialAction e.equiv ∧
    e.upperAction.Equivariant (X.alongHom (Hull.incl F.T.τ.range)) (d.upperInvariants X).val ∧
    ∀ i c, e.monomialAction.ρ (single i c) = single i c ⊗ₜ[K] F.T.characterCoord i.val

theorem upperPresentation_of_scheme (h : Nonempty (d.SchemeUpperIso X)) :
    d.UpperPresentation X := by
  obtain ⟨e⟩ := h
  exact ⟨e,rationalIso_of_equivariant e.upperAction_equivariant,e.upperAction_val,
    e.monomialAction_single⟩

structure HeightPresentation (hd : G.separating) (e : d.HeightSum X ≃ₐ[K] d.SectionSum) :
    Prop where
  height : ∀ m z, (∀ i : d.Λ, d.height i.val ≠ m → e z i = 0) ↔
    z ∈ (d.heightFiltration X).stepSummand m
  negative : ∀ m : ℤ, m < 0 → d.W X.rep m = ⊥
  vanishing : ∀ m : ℤ, m < 0 → Subsingleton ((d.heightFiltration X).stepQuotient m)
  zero : ∀ x : B, x ∈ d.W X.rep 0 ↔ ∃ c : K, algebraMap K B c = x
  zero_class : Function.Bijective (LinearMap.toSpanSingleton K _
    ((d.heightFiltration X).stepClass 0 ⟨1,d.W_one X⟩))
  rational : ∃ (Y : G.AlgebraAction (d.HeightSum X)) (Z : G.AlgebraAction d.SectionSum),
    (d.heightFiltration X).StepInduced X Y ∧ SectionAction hd Z ∧ RationalIso Y Z e ∧
    Representation.TestMap Y.rep Z.rep e.toLinearMap ∧
    Representation.TestMap Z.rep Y.rep e.symm.toLinearMap ∧
    Representation.QuotientAction (d.heightFiltration X).stepQuotient
      Y.rep X.rep (d.heightFiltration X).space (d.heightFiltration X).stepClass ∧
    ∀ i : d.Λ, Representation.TestMap (Induced.rep hd d.weights i.val)
      Y.rep (e.symm.toLinearMap.comp (d.sectionEntry i))

structure DegreePresentation (e : d.HeightSum X ≃ₐ[K] d.SectionSum)
    (P : ℕ → Submodule K B) : Prop where
  coefficients : ∀ (q : ℕ) (z : d.HeightSum X),
    (∀ i : d.Λ, d.degree i.val ≠ q → e z i = 0) ↔
      z ∈ (d.heightFiltration X).stepPart (P q)
  sections : ∀ (q : ℕ) (i : d.Λ) (x : d.nabla i.val), x ≠ 0 →
    (e.symm (d.sectionEntry i x) ∈ (d.heightFiltration X).stepPart (P q) ↔ d.degree i.val = q)

namespace HeightIso

variable {d X} (e : d.HeightIso X)

theorem presentation [IsDomain d.Cartan] (hd : G.separating)
    (hex : d.Expansion) (hf : Module.Finite K (d.nabla 0)) :
    d.HeightPresentation X hd e.direct := by
  obtain ⟨Y,Z,hY,hZ,he,ht,ht',hq⟩ := e.direct_rational hd
  exact ⟨e.direct_height_iff,fun _ => e.W_negative,fun _ => e.heightQuotient_negative,
    e.W_zero_iff hex hf,e.zeroClass_bijective hex hf,
    Y,Z,hY,hZ,rationalIso_of_equivariant he,ht,ht',hq,e.directSection_test hZ he⟩

theorem degrees (P : ℕ → Submodule K B)
    (hf : ∀ (q : ℕ) (z : d.GrW X),
      e.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X (P q) z) :
    d.DegreePresentation X e.direct P := by
  constructor
  · intro q z
    exact (d.mem_sectionPiece d.degree q _).symm.trans
      (e.direct_induced _ _ _ (hf q) z)
  · exact fun q i _ hx => e.directSection_induced _ _ _ (hf q) i hx

end HeightIso
end CharTwo.AffineGroup.Flag.Data
