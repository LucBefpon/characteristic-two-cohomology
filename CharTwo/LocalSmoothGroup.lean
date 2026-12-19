import CharTwo.LocalSmoothUniversal
import CharTwo.LocalPointGroup
import CharTwo.SymbolBiaction

/-!
# Integral affine groups over the algebraically closed base field are smooth

A correction exists at the generic point. The associated ideal is stable
under lifts of translations, hence its zero set has no rational points.
The weak Nullstellensatz turns this into a global correction, splitting
the first infinitesimal neighborhood of a finite presentation.
-/

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Local.Thickening
variable {K R A ι : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A)

omit [Algebra.FiniteType K A] in
theorem translate_good [Algebra.FiniteType K R] (hs : G.separating)
    (p : R →ₐ[K] A) (hp : Function.Surjective p) (hz : Small p)
    (hl : ∀ f : A →ₐ[K] A, ∃ g : R →ₐ[K] R, ∀ x, p (g x) = f (p x))
    (hr : ∃ r ∈ good hz, p r ≠ 0) : (1 : R) ∈ good hz := by
  obtain ⟨r,hr,hr'⟩ := hr
  obtain ⟨z,hz'⟩ : ∃ z : G.Point K, z.eval (p r) ≠ 0 := by
    by_contra! he
    exact hr' (hs (fun z => (he z).trans (map_zero _).symm))
  by_contra h
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal (good hz)
    (fun he => h (by rw [he];exact Submodule.mem_top))
  obtain ⟨χ,hχ⟩ := Vertex.maximal_character K M
  have hk : RingHom.ker p.toRingHom ≤ RingHom.ker χ.toRingHom := by
    intro x hx
    change χ x = 0
    exact IsNilpotent.eq_zero ⟨2,by rw [pow_two,← map_mul,hz x x hx hx,map_zero]⟩
  let y : G.Point K := ⟨p.liftOfSurjective hp χ hk⟩
  let b := y⁻¹ * z
  obtain ⟨s,hs⟩ := hl (G.rightPull b)
  obtain ⟨t,ht⟩ := hl (G.rightPull b⁻¹)
  have he (a) : G.rightPull b (G.rightPull b⁻¹ a) = a := by
    rw [← AlgHom.comp_apply,← G.rightPull_mul,mul_inv_cancel,G.rightPull_one,AlgHom.id_apply]
  have hv := transport hz s t (G.rightPull b) (G.rightPull b⁻¹) hs ht he hr
  apply hz'
  calc
    _ = (y*b).eval (p r) := by rw [show y*b = z from mul_inv_cancel_left y z]
    _ = y.eval (G.rightPull b (p r)) := (G.regular_right (p r) b y).symm
    _ = y.eval (p (s r)) := by rw [hs]
    _ = χ (s r) := AlgHom.liftOfSurjective_apply p hp χ hk (s r)
    _ = 0 := RingHom.mem_ker.mp (by rw [hχ];exact hm hv)

variable [CharP K 2]

theorem smooth_of_domain [IsDomain A] : G.Smooth := by
  obtain ⟨n,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K A)
  have hg := G.translate_good G.separating_of_reduced (project π)
    (project_onto π hπ) (small π) (universal π (project π) (project_onto π hπ) (small π))
    (good_nonzero π hπ)
  obtain ⟨s,hs⟩ := section_of_good (project_onto π hπ) (small π) hg
  intro R S _ _ _ _ p hp hz f
  obtain ⟨g,hg⟩ := universal π p hp hz f
  exact ⟨g.comp s,AlgHom.ext fun a => (hg (s a)).trans (congrArg f (hs a))⟩

theorem Hull.smooth {G : AffineGroup K A} (H : Subgroup (G.Point K))
    (hc : G.Connected (H : Set (G.Point K))) : (scheme H).Smooth := by
  let := Hull.domain H hc
  intro R S _ _ _ _ q
  exact (Hull.scheme H).smooth_of_domain q

end
end CharTwo.AffineGroup
