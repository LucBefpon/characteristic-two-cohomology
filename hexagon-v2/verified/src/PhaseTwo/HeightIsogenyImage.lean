import PhaseTwo.KernelFixedRees
import PhaseTwo.KernelFixedInjective
import PhaseTwo.HeightCohomology
import PhaseTwo.HeightIsogenyRange

/-! # Comparing both induced actions with the scheme kernel of a central pullback -/
namespace PhaseTwo.HeightIsogeny
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [Algebra.FiniteType K A] [Algebra.FiniteType K B] {H : AffineGroup K A} {G : AffineGroup K B}
  {π : H.Hom G}
open FrobeniusAction HeightGraded KernelExact
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {X : G.AlgebraAction R} {Y : H.AlgebraAction S}
  {U : G.frobeniusTwist.AlgebraAction R} {V : H.frobeniusTwist.AlgebraAction S}
  {J : Increasing K R} {P : Increasing K S} {f : R →ₐ[K] S}

structure Image (π : H.Hom G) (p : InducedActions J X U) (q : InducedActions P Y V)
    (hf : J.Preserves P f) : Prop where
  strict : ∀ m x, f x ∈ P.space m ↔ x ∈ J.space m
  injection : Function.Injective f
  range : f.range = π.frobeniusTwist.kernelFixed V
  reesOver : q.rees.Over p.rees π hf.reesMap
  grOver : q.gr.Over p.gr π hf.grMap
  reesTwistOver : q.reesTwist.Over p.reesTwist π.frobeniusTwist hf.reesMap
  grTwistOver : q.grTwist.Over p.grTwist π.frobeniusTwist hf.grMap
  reesInjection : Function.Injective hf.reesMap
  grInjection : Function.Injective hf.grMap
  reesRange : hf.reesMap.range = π.frobeniusTwist.kernelFixed q.reesTwist
  grRange : hf.grMap.range = π.frobeniusTwist.kernelFixed q.grTwist

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem twist_isogeny (hπ : CentralIsogeny π) : CentralIsogeny π.frobeniusTwist :=
  Clauses.centralIsogeny_scalarExtension (Relative.Scalars K) hπ

omit [Algebra.FiniteType K B] in
theorem image (redH : H.Reductive) (hπ : CentralIsogeny π)
    (p : InducedActions J X U) (q : InducedActions P Y V)
    (hf : J.Preserves P f) (he : Y.Over X π f) (het : V.Over U π.frobeniusTwist f)
    (hi : Function.Injective f) (href : ∀ m x, f x ∈ P.space m → x ∈ J.space m)
    (hr : f.range = π.frobeniusTwist.kernelFixed V) :
    Image π p q hf where
  strict m x := ⟨href m x,hf m x⟩
  injection := hi
  range := hr
  reesOver := HeightLevi.reesMap_over he hf p.onRees q.onRees
  grOver := HeightLevi.grMap_over he hf p.onGr q.onGr
  reesTwistOver := HeightLevi.reesMap_over het hf p.onReesTwist q.onReesTwist
  grTwistOver := HeightLevi.grMap_over het hf p.onGrTwist q.onGrTwist
  reesInjection := rees_injective hf hi
  grInjection := gr_injective hf href
  reesRange := rees_range hf het href hr p.onReesTwist q.onReesTwist
  grRange := gr_range hf het href hr p.onReesTwist q.onReesTwist
    (twist_red redH) (twist_isogeny hπ) p.onGrTwist q.onGrTwist q.projectionTwist

end
end PhaseTwo.HeightIsogeny
