import PhaseTwo.ManuscriptLevi
import PhaseTwo.ABCanonicalDerived
import PhaseTwo.RepDStrict
import CharTwo.DirectA
import CharTwo.DirectB

/-!
# Evaluation, symbols, weights and degrees

The two statement checks use the external sums of the order quotients
and of the induced modules. The Levi inputs specify the parabolic product
functor. Reductivity of its complement is a conclusion.
-/
namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.Extension.ConstantRees
open PhaseTwo.Clauses
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

variable (K : Type) [Field K] [CharP K 2]

/-- Theorem A and Corollary 7.5, including the factorization in the
paragraph following A. Naturality in AOver covers all homomorphisms.
The splitting squares have the two specified classes of arrows. -/
structure Evaluation : Prop where
  comparisons : Direct.AOver K
  ring : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (red : G.Reductive),
    (∀ (e : Direct.Maps G red.smooth) (q : ℕ) (x : G.T),
      x ∈ G.F q ↔ (e.tate x).val ∈ Highest.involutionMaximal G ^ q) ∧
    (∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ) ∧
    TightRegular.{u} G.FirstExt ∧ TightRegular.{u} G.T
  central : ∀ {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {L : AffineGroup K B} (red : G.Reductive) (redL : L.Reductive)
    (π : L.Hom G), CentralIsogeny π →
    ∀ x : G.FirstExt, π.pullT (splitting red x) = splitting redL (π.pullExt x)
  levi : ∀ {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {L : AffineGroup K B} (red : G.Reductive) (ι : L.Hom G),
    ABComplement.Geometric ι → ∃ redL : L.Reductive,
      (∀ x, ι.pullT (splitting red x) = splitting redL (ι.pullExt x)) ∧
      Function.Surjective ι.pullExt ∧ Function.Surjective ι.pullT ∧
      ∀ f : G.FirstExt →ₐ[K] L.FirstExt, L.extAction.Over G.extAction ι f →
        ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt,
          L.extAction.Equivariant L.extAction ψ ∧
          (∀ q, ∀ x ∈ L.FirstExtq q, ψ x ∈ L.FirstExtq q) ∧ f = ψ.comp ι.pullExt

theorem theoremA : Evaluation.{u} K := by
  refine ⟨Direct.theoremAFields K,?_,?_,?_⟩
  · intro A _ _ _ G red
    obtain ⟨_,h,hs,hr⟩ := PhaseTwo.theoremA.{u} red
    refine ⟨?_,hs,hr⟩
    intro e q x
    rw [Direct.unique red e]
    exact h q x
  · intro A B _ _ _ _ _ _ G L red redL π hπ
    exact theoremA_central redL red π hπ
  intro A B _ _ _ _ _ _ G L red ι h
  obtain ⟨redL,hL⟩ := (geometric_levi red).mp h
  obtain ⟨hs,he,ht,_,_,hf⟩ := PhaseTwo.theoremA_levi redL red ι hL
  exact ⟨redL,hs,he,ht,fun f h => (hf f h).2.2⟩

variable [IsAlgClosed K]

/-- Theorem B. BOver includes existence of flags, arbitrary prescribed
torus and Borel, degree placement and the formal character series.
Strictness is stated up to the first stage equal to the whole module. -/
structure Weights : Prop where
  presentations : Direct.BOver K
  at_flag : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (red : G.Reductive) {F : G.Flag} (d : F.Data),
    (∃ J : d.GoodFiltration (G.extUntwist red.smooth),
      Rep.StrictToEnd J ∧ J.Rational (G.separating_of_smooth red.smooth)) ∧
    (∃ J : d.GoodFiltration (G.tateUntwist red.smooth),
      Rep.StrictToEnd J ∧ J.Rational (G.separating_of_smooth red.smooth)) ∧
    Rev59.Release.CanonicalPackage G d.D ∧ ABCanonical.Classification G.extAction_graded d.D d.D
  kernels : ∀ {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {L : AffineGroup K B} (red : G.Reductive) (ι : L.Hom G),
    (∃ ρ : (splitTorus K 1).Hom G, ABComplement.SchemeComplement ρ ι) →
    ∃ redL : L.Reductive, Nonempty L.Flag ∧ ∀ F : L.Flag, Nonempty F.Data ∧ ∀ d : F.Data,
      LeviCheck.RationalRestriction d (L.separating_of_smooth redL.smooth)
        ((G.extUntwist red.smooth).alongHom ι) (L.extUntwist redL.smooth)
        (Untwist.extend ι.pullExt) ∧
      LeviCheck.RationalRestriction d (L.separating_of_smooth redL.smooth)
        ((G.tateUntwist red.smooth).alongHom ι) (L.tateUntwist redL.smooth)
        (Untwist.extend ι.pullT)

theorem theoremB : Weights K := by
  refine ⟨Direct.theoremB K,?_,?_⟩
  · intro A _ _ _ G red F d
    have w := Direct.at_flag d red
    have hs := G.separating_of_smooth red.smooth
    obtain ⟨_,_,_,_,_,_,_,_,_,hc⟩ := Rev59.Release.theoremB_core_algClosed red d
    exact ⟨(Rep.strict_good_iff hs).mp ⟨w.ext_good.choose⟩,
      (Rep.strict_good_iff hs).mp ⟨w.tate_good.choose⟩,hc,ABCanonical.theoremB_canonical red d⟩
  intro A B _ _ _ _ _ _ G L red ι h
  obtain ⟨ρ,h⟩ := h
  have redL := complement_reductive red h
  obtain ⟨hF,hd⟩ := root_data_existence K L redL
  exact ⟨redL,hF,fun F => ⟨hd F,fun d =>
    LeviCheck.theoremB_levi_rational redL red ι (ABComplement.SchemeComplement.levi h redL) d⟩⟩

end
end PhaseTwo.Manuscript
