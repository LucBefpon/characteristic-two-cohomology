import CharTwo.VertexLattice
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Uniform denominators on a punctured finite cover

Consider a domain finite over a polynomial subalgebra with at least
two variables. A fraction regular wherever any one of those variables is
invertible has a denominator independent of the fraction. The same result
applies to a family of fractions with values in any common field.
-/

noncomputable section
namespace CharTwo.Vertex.Normalize

open MvPolynomial
set_option autoImplicit false

variable {ι σ K A F : Type} [Field K] [CommRing A] [Algebra K A]
    [Field F] (e : A →+* F)

/-- Multipliers bringing a fraction into the given domain. -/
def denominators (y : F) : Ideal A where
  carrier := {a | ∃ b : A, e a * y = e b}
  zero_mem' := ⟨0,by rw [map_zero,zero_mul]⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [map_add,add_mul,hu,hv,map_add]⟩
  smul_mem' := by
    rintro c a ⟨u,hu⟩
    exact ⟨c*u,by rw [smul_eq_mul,map_mul,mul_assoc,hu,map_mul]⟩

variable {e} {L : Submodule K A} {w : σ → A}

theorem Normalized.coord_ne (h : Normalized L w) (i : σ) : w i ≠ 0 := by
  rw [← aeval_X (R := K) w i]
  exact (map_ne_zero_iff _ h.2.1).mpr (X_ne_zero i)

/-- The two-variable uniform denominator calculation in a common field. -/
theorem Normalized.uniform [Nontrivial σ] (h : Normalized L w)
    (he : Function.Injective e) :
    ∃ c : A, c ≠ 0 ∧ ∀ y : F, (∀ i, w i ∈ (denominators e y).radical) →
      c ∈ denominators e y := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne σ
  obtain ⟨c,hc,hm⟩ := h.multiplier hij
  refine ⟨c,hc,?_⟩
  intro y hy
  obtain ⟨m,x,hx⟩ := hy i
  obtain ⟨n,z,hz⟩ := hy j
  have hcross : w j ^ n * x = w i ^ m * z := by
    apply he
    rw [map_mul,map_mul,← hx,← hz,mul_left_comm]
  obtain ⟨b,hb⟩ := hm m n x z hcross
  refine ⟨b,?_⟩
  apply mul_left_cancel₀ (show e (w i ^ m) ≠ 0 by
    rw [map_pow]; exact pow_ne_zero m ((map_ne_zero_iff e he).mpr (h.coord_ne i)))
  rw [mul_left_comm,hx,← map_mul,hb,map_mul]

/-- The coordinates need only belong to the radical of the ideal of the
actual cover in order to bound every denominator. -/
theorem Normalized.uniform_of_cover [Nontrivial σ] (h : Normalized L w)
    (he : Function.Injective e) (r : ι → A)
    (hp : ∀ i, w i ∈ (Ideal.span (Set.range r)).radical) :
    ∃ c : A, c ≠ 0 ∧ ∀ y : F, (∀ i, r i ∈ (denominators e y).radical) →
      c ∈ denominators e y := by
  obtain ⟨c,hc,hu⟩ := h.uniform he
  refine ⟨c,hc,fun y hy => hu y ?_⟩
  have hle : Ideal.span (Set.range r) ≤ (denominators e y).radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hy i
  exact fun i => ((Ideal.radical_mono hle).trans (Ideal.radical_idem _).le) (hp i)

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- Clearing a uniform denominator embeds the source as a submodule of
the finite target algebra. -/
theorem finite_of_uniform [IsNoetherianRing R] (f : R →+* A) (hf : f.Finite)
    (g : S →+* F) (hg : Function.Injective g) (he : Function.Injective e)
    (hcompat : ∀ x, g (algebraMap R S x) = e (f x))
    {c : A} (hc : c ≠ 0) (h : ∀ x, c ∈ denominators e (g x)) :
    Module.Finite R S := by
  let := f.toAlgebra
  let : Module.Finite R A := hf
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice h
  let u : S →ₗ[R] A :=
    { toFun := p
      map_add' := fun x y => by
        apply he
        rw [← hp,map_add,mul_add,hp,hp,map_add]
      map_smul' := fun r x => by
        apply he
        change e (p (r • x)) = e (r • p x)
        rw [← hp,Algebra.smul_def,Algebra.smul_def,map_mul,hcompat,mul_left_comm,hp,map_mul]
        rfl }
  apply Module.Finite.of_injective u
  intro x y hxy
  apply hg
  apply mul_left_cancel₀ ((map_ne_zero_iff e he).mpr hc)
  rw [hp,hp,show p x = p y from hxy]

end
end CharTwo.Vertex.Normalize
