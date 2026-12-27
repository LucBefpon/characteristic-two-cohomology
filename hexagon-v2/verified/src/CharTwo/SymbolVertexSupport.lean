import CharTwo.VertexRadical
import CharTwo.Finite
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Finiteness of the vertex kernel

The restriction kernel in polynomial cohomology has finite dimension over
the base field. Each of its elements generates a cyclic module supported at
the augmentation, hence a finite-dimensional module. Noetherianity supplies
a finite sum of such modules. This is the bounded-degree step used before
the vertex theorem, independently of any higher Čech vanishing.
-/

namespace CharTwo.Symbol
open Vertex Vertex.Cover
noncomputable section
set_option autoImplicit false

variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]

/-- An affine quotient supported at a specified rational point is finite. -/
theorem finite_at_point [Algebra.FiniteType K R] (e : R →ₐ[K] K) (I : Ideal R)
    (h : RingHom.ker e ≤ I.radical) : Module.Finite K (R ⧸ I) := by
  let : Algebra.FiniteType K (R ⧸ I) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
  have : Algebra.IsIntegral K (R ⧸ I) := by
    constructor
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
    let b := a - algebraMap K R (e a)
    have hb : b ∈ RingHom.ker e := by
      rw [RingHom.mem_ker]
      change e (a - algebraMap K R (e a)) = 0
      rw [map_sub, AlgHom.commutes]
      exact sub_self (e a)
    obtain ⟨n, hn⟩ := h hb
    have hz : (Ideal.Quotient.mkₐ K I b) ^ n = 0 := by
      rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hn
    have hi : IsIntegral K (Ideal.Quotient.mkₐ K I b) := by
      apply IsIntegral.of_pow (Nat.succ_pos n)
      rw [pow_succ, hz, zero_mul]
      exact isIntegral_zero
    have he : Ideal.Quotient.mkₐ K I b + algebraMap K (R ⧸ I) (e a) =
        Ideal.Quotient.mkₐ K I a := by
      change Ideal.Quotient.mkₐ K I (a - algebraMap K R (e a)) + _ = _
      rw [map_sub, AlgHom.commutes, sub_add_cancel]
    exact he ▸ hi.add (isIntegral_algebraMap (x := e a))
  exact Algebra.IsIntegral.finite

/-- An ideal of a finite-type algebra supported at one rational point has
finite vector-space dimension. The annihilator may depend on the element. -/
theorem finite_at_point_ideal [Algebra.FiniteType K R] (e : R →ₐ[K] K)
    (J : Ideal R) (h : ∀ x ∈ J, RingHom.ker e ≤ (Submodule.span R {x}).annihilator.radical) :
    Module.Finite K (J.restrictScalars K) := by
  let := Algebra.FiniteType.isNoetherianRing K R
  have fg := IsNoetherian.noetherian J
  revert h
  induction J, fg using Submodule.fg_induction with
  | singleton x =>
    intro hx
    have ha := hx x (Submodule.subset_span (Set.mem_singleton x))
    rw [Submodule.annihilator_span_singleton] at ha
    let := finite_at_point e _ ha
    have hf := Module.Finite.equiv
      ((LinearMap.toSpanSingleton R R x).quotKerEquivRange.restrictScalars K)
    rw [LinearMap.range_toSpanSingleton] at hf
    exact hf
  | sup I J _ _ hI hJ =>
    intro h
    let := hI (fun x hx => h x (Submodule.mem_sup_left hx))
    let := hJ (fun x hx => h x (Submodule.mem_sup_right hx))
    rw [Submodule.restrictScalars_sup]
    exact Submodule.finite_sup _ _

variable [DecidableEq ι]

/-- Local vanishing of a class places the augmentation in the radical of its
annihilator, even when the associated scheme is nonreduced. -/
theorem finite_res_kernel [Algebra.FiniteType K R] (e : R →ₐ[K] K) (r : ι → R)
    (he : (Ideal.span (Set.range r)).radical = RingHom.ker e) :
    Module.Finite K ((RingHom.ker (res r)).restrictScalars K) := by
  apply finite_at_point_ideal e
  intro x hx
  have hs : Ideal.span (Set.range r) ≤ (Submodule.span R {x}).annihilator.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := (res_ker r x).mp hx i
    exact ⟨n, (Submodule.mem_annihilator_span_singleton x _).mpr hn⟩
  rw [← he]
  exact (Ideal.radical_mono hs).trans (Ideal.radical_idem _).le

variable [CharP K 2] {D : Differential K (Poly ι K)}

/-- Finite support at the vertex, proved before any use of SectionHigh. -/
theorem finite_vertex_kernel [Fintype ι] (h : Quadratic D) :
    Module.Finite K ((RingHom.ker (Vertex.restrict D)).restrictScalars K) := by
  let := D.cohomology_finiteType
  exact finite_res_kernel (K := K) (R := D.H) (augmentation h) (squareClass D)
    (squareIdeal_radical h)

end
end CharTwo.Symbol
