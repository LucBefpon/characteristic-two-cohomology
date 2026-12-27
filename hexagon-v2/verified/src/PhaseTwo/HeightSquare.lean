import CharTwo.IncreasingMap

/-! # A commuting square of filtered maps on Rees algebras and on symbols -/
namespace PhaseTwo.HeightNatural
noncomputable section
open CharTwo
set_option autoImplicit false
variable {K R S T U : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    {I : Increasing K R} {J : Increasing K S} {P : Increasing K T} {Q : Increasing K U}
    {f : R →ₐ[K] S} {g : T →ₐ[K] U} {p : R →ₐ[K] T} {q : S →ₐ[K] U}
    (hf : I.Preserves J f) (hg : P.Preserves Q g)
    (hp : I.Preserves P p) (hq : J.Preserves Q q)
    (he : ∀ x, q (f x) = g (p x))

include he

theorem rees (z : I.rees) : hq.reesMap (hf.reesMap z) = hg.reesMap (hp.reesMap z) := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro m
  rw [hq.coeff,hf.coeff,hg.coeff,hp.coeff,he]

theorem graded (z : I.Gr) : hq.grMap (hf.grMap z) = hg.grMap (hp.grMap z) := by
  obtain ⟨a,rfl⟩ := I.proj_surjective z
  exact congrArg Q.proj (rees hf hg hp hq he a)

end
end PhaseTwo.HeightNatural
