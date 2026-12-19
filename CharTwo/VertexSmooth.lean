import CharTwo.LocalSmoothUniversal
import CharTwo.SmoothLift

/-!
# Formal smoothness with arbitrary test algebras

The section of the first infinitesimal neighborhood of one polynomial
presentation detects `AffineGroup.Smooth`. The canonical presentation uses
one variable per element, so no finiteness hypothesis is needed.

The test algebras can live in two universes independent of the field and
coordinate algebra. Lift a set of polynomial generators and use a power
of the ideal of relations annihilated by that lift. All thickenings used
in applying the original smoothness hypothesis stay in the universe of
the coordinate algebra.
-/
namespace CharTwo.AffineGroup
noncomputable section
open MvPolynomial Local.Thickening
set_option autoImplicit false

universe v w

variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A}

/-- Any polynomial presentation gives a single square-zero test. -/
theorem smooth_iff_section (G : AffineGroup K A) (π : MvPolynomial ι K →ₐ[K] A)
    (hπ : Function.Surjective π) :
    G.Smooth ↔ ∃ s : A →ₐ[K] Neighborhood π, (project π).comp s = AlgHom.id K A := by
  constructor
  · intro h
    exact h (project π) (project_onto π hπ) (small π) (AlgHom.id K A)
  rintro ⟨s,hs⟩ R S _ _ _ _ p hp hz f
  obtain ⟨g,hg⟩ := universal π p hp hz f
  refine ⟨g.comp s,AlgHom.ext fun a => ?_⟩
  exact (hg (s a)).trans (congrArg f (DFunLike.congr_fun hs a))

/-- Use the presentation with a variable for each element of A. -/
theorem smooth_iff_canonical_section (G : AffineGroup K A) :
    let π : MvPolynomial A K →ₐ[K] A := aeval id
    G.Smooth ↔ ∃ s : A →ₐ[K] Neighborhood π, (project π).comp s = AlgHom.id K A :=
  G.smooth_iff_section _ fun a => ⟨X a,aeval_X id a⟩

variable {R : Type v} {S : Type w} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

/-- Lifts against surjections with nilpotent kernel in independent universes. -/
theorem Smooth.lift_nilpotent (h : G.Smooth) (p : R →ₐ[K] S) (hp : Function.Surjective p)
    (hn : IsNilpotent (RingHom.ker p)) (f : A →ₐ[K] S) :
    ∃ g : A →ₐ[K] R, p.comp g = f := by
  let π : MvPolynomial A K →ₐ[K] A := aeval id
  have hπ : Function.Surjective π := fun a => ⟨X a,aeval_X id a⟩
  choose r hr using hp
  let g : MvPolynomial A K →ₐ[K] R := aeval fun a => r (f a)
  have he : p.comp g = f.comp π := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,g,aeval_X,hr,π,id_eq]
  have hk : Ideal.map g.toRingHom (RingHom.ker π) ≤ RingHom.ker p := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change p (g a) = 0
    rw [show p (g a) = f (π a) from DFunLike.congr_fun he a,RingHom.mem_ker.mp ha,map_zero]
  obtain ⟨n,hn⟩ := hn
  have hz : (RingHom.ker π)^(n+1) ≤ RingHom.ker g := by
    intro a ha
    have e := Ideal.mem_map_of_mem g.toRingHom ha
    rw [Ideal.map_pow] at e
    have hz : g a ∈ (RingHom.ker p)^(n+1) := pow_le_pow_left' hk _ e
    rw [pow_succ,hn,zero_mul,Ideal.zero_eq_bot] at hz
    exact hz
  let t := Ideal.Quotient.liftₐ _ g (fun _ ha => hz ha)
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  obtain ⟨s,hs⟩ := h.lift_pow (RingHom.ker π) e.symm.toAlgHom n
  refine ⟨t.comp s,AlgHom.ext fun a => ?_⟩
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (s a)
  have hxa : π x = a := by
    apply e.symm.injective
    rw [show e.symm (π x) = Ideal.Quotient.mk _ x from
      Ideal.quotientKerAlgEquivOfSurjective_symm_apply hπ x]
    have hsa := DFunLike.congr_fun hs a
    rw [AlgHom.comp_apply,←hx] at hsa
    exact hsa
  rw [AlgHom.comp_apply,AlgHom.comp_apply,←hx]
  exact (show p (g x) = f (π x) from DFunLike.congr_fun he x).trans (congrArg f hxa)

/-- The defining square-zero lifting property, for arbitrary R and S. -/
theorem Smooth.lift_square_zero (h : G.Smooth) (p : R →ₐ[K] S) (hp : Function.Surjective p)
    (hz : ∀ x y : R, p x = 0 → p y = 0 → x*y = 0) (f : A →ₐ[K] S) :
    ∃ g : A →ₐ[K] R, p.comp g = f := by
  apply h.lift_nilpotent p hp _ f
  refine ⟨2,?_⟩
  rw [pow_two,Ideal.zero_eq_bot]
  exact le_bot_iff.mp (Ideal.mul_le.mpr fun x hx y hy => hz x y hx hy)

end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.smooth_iff_section
#print axioms CharTwo.AffineGroup.smooth_iff_canonical_section
#print axioms CharTwo.AffineGroup.Smooth.lift_nilpotent
#print axioms CharTwo.AffineGroup.Smooth.lift_square_zero
